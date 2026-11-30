import LeanProofs.Szele
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Section 4: Disproof and rectification of the cyclic Panaitopol conjecture (Theorem 8)

This file formalizes all three parts of Theorem 8 of the manuscript (Cohen's Conjecture 59):
1. Infinitely many counterexamples `c_{3n} > c_3 c_n` along every geometric progression `{3^k r}`
   (given Erdős's divergence `c_N / N → ∞`), plus exact kernel verification of `(3, 4)`.
2. Exact kernel verification of all eight missed exceptions `(4, h)` (`4 ≤ h ≤ 11`),
   the equality `c_{35} = 91 = c_5 c_7` at `(5, 7)`, and `c_{48} = 133 < 145 = c_4 c_{12}`.
3. Uniform bound `m / c_m ≤ 4 / 5` for all `m ≥ 4`, and the rectified finiteness theorem
   showing `c_{mn} < c_m c_n` for all `4 ≤ m ≤ n` with `n ≥ N_0` (given Erdős's asymptotic).
-/

namespace CyclicNumbers

open Filter Real

/-- Direct kernel-verified first counterexample `(3, 4)` to Cohen's Conjecture 59. -/
theorem theorem8_counterexample_3_4 :
    c (3 * 4) = 29 ∧ c 3 * c 4 = 15 ∧ c (3 * 4) > c 3 * c 4 := by
  refine ⟨c_twelve, ?_, ?_⟩
  · rw [c_three, c_four]
  · rw [c_twelve, c_three, c_four]; omega

/-- **Theorem 8(1)**: For every `r ≥ 1`, `{k | c_{3 · 3^k r} > c_3 c_{3^k r}}` is infinite
(under Erdős's divergence `c_N / N → ∞`). -/
theorem theorem8_part1_infinitely_many_m3
    (hDiv : Tendsto (fun n : ℕ => (c n : ℝ) / (n : ℝ)) atTop atTop)
    {r : ℕ} (hr : 1 ≤ r) :
    {k : ℕ | c (3 * (3 ^ k * r)) > c 3 * c (3 ^ k * r)}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Since the set is finite, it is bounded above by some K - 1
  have hbdd : ∃ K : ℕ, ∀ k ≥ K, c (3 * (3 ^ k * r)) ≤ 3 * c (3 ^ k * r) := by
    by_cases hemp : {k : ℕ | c (3 * (3 ^ k * r)) > c 3 * c (3 ^ k * r)} = ∅
    · refine ⟨0, fun k _ => ?_⟩
      have hnot : ¬(c (3 * (3 ^ k * r)) > c 3 * c (3 ^ k * r)) := by
        intro h
        have : k ∈ (∅ : Set ℕ) := hemp ▸ h
        exact this
      rw [c_three] at hnot
      omega
    · have hne : hfin.toFinset.Nonempty := by
        rcases Set.ne_empty_iff_nonempty.mp hemp with ⟨x, hx⟩
        exact ⟨x, hfin.mem_toFinset.mpr hx⟩
      refine ⟨hfin.toFinset.max' hne + 1, fun k hk => ?_⟩
      have hnot : ¬(c (3 * (3 ^ k * r)) > c 3 * c (3 ^ k * r)) := by
        intro h
        have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr h
        have hle := Finset.le_max' hfin.toFinset k hmem
        omega
      rw [c_three] at hnot
      omega
  rcases hbdd with ⟨K, hK⟩
  -- Induction on j: c (3^(K+j) * r) ≤ 3^j * c (3^K * r)
  have hind : ∀ j : ℕ, c (3 ^ (K + j) * r) ≤ 3 ^ j * c (3 ^ K * r) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      have hexp : 3 ^ (K + (m + 1)) * r = 3 * (3 ^ (K + m) * r) := by
        rw [show K + (m + 1) = (K + m) + 1 by omega, pow_succ]
        ring
      rw [hexp]
      calc c (3 * (3 ^ (K + m) * r))
          ≤ 3 * c (3 ^ (K + m) * r) := hK (K + m) (by omega)
        _ ≤ 3 * (3 ^ m * c (3 ^ K * r)) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (m + 1) * c (3 ^ K * r) := by rw [pow_succ]; ring
  -- Divide by 3^(K+j) * r to obtain a uniform upper bound, contradicting hDiv
  let B : ℝ := (c (3 ^ K * r) : ℝ) / ((3 ^ K * r : ℕ) : ℝ)
  have hbound : ∀ j : ℕ, (c (3 ^ (K + j) * r) : ℝ) / ((3 ^ (K + j) * r : ℕ) : ℝ) ≤ B := by
    intro j
    have hpos_j : (0 : ℝ) < ((3 ^ (K + j) * r : ℕ) : ℝ) := by positivity
    have hpos_K : (0 : ℝ) < ((3 ^ K * r : ℕ) : ℝ) := by positivity
    have hleR : (c (3 ^ (K + j) * r) : ℝ) ≤ (3 : ℝ) ^ j * (c (3 ^ K * r) : ℝ) := by
      exact_mod_cast hind j
    have hden : ((3 ^ (K + j) * r : ℕ) : ℝ) = (3 : ℝ) ^ j * ((3 ^ K * r : ℕ) : ℝ) := by
      push_cast
      rw [pow_add]
      ring
    calc (c (3 ^ (K + j) * r) : ℝ) / ((3 ^ (K + j) * r : ℕ) : ℝ)
        ≤ ((3 : ℝ) ^ j * (c (3 ^ K * r) : ℝ)) / ((3 : ℝ) ^ j * ((3 ^ K * r : ℕ) : ℝ)) := by
          rw [hden]
          exact div_le_div_of_nonneg_right hleR (by positivity)
      _ = B := by
          dsimp [B]
          rw [mul_div_mul_left _ _ (by positivity)]
  -- Extract contradiction from hDiv
  have hev := (tendsto_atTop.mp hDiv) (B + 1)
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have h3ge : N ≤ 3 ^ (K + N) * r := by
    have h1 : N ≤ 3 ^ N := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3))
    have h2 : 3 ^ N ≤ 3 ^ (K + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc N ≤ 3 ^ N := h1
      _ ≤ 3 ^ (K + N) := h2
      _ = 3 ^ (K + N) * 1 := (mul_one _).symm
      _ ≤ 3 ^ (K + N) * r := Nat.mul_le_mul_left _ hr
  have hgt := hN (3 ^ (K + N) * r) h3ge
  have hle := hbound N
  linarith

private lemma table_thm8_m4 : ∀ i : Fin 8,
    let k := i.1 + 4
    first48Cyclics[4 * k - 1]'(by simp [first48Cyclics]; omega) >
    first48Cyclics[3]'(by simp [first48Cyclics]) *
    first48Cyclics[k - 1]'(by simp [first48Cyclics]; omega) := by
  decide

/-- **Theorem 8(2a)**: All eight missed exceptions `(4, h)` (`4 ≤ h ≤ 11`, Table 3). -/
theorem theorem8_part2_missed_m4 :
    ∀ h ∈ Finset.Icc 4 11, c (4 * h) > c 4 * c h := by
  intro h hh
  have hbounds := Finset.mem_Icc.mp hh
  have hi : h - 4 < 8 := by omega
  have hspec := table_thm8_m4 ⟨h - 4, hi⟩
  have hkh : h - 4 + 4 = h := by omega
  rw [c_eq_first48 (by omega) (by omega),
      c_eq_first48 (by omega) (by omega),
      c_eq_first48 (by omega) (by omega)]
  simpa [hkh] using hspec

/-- **Theorem 8(2b)**: Exact equality `c_{35} = 91 = c_5 c_7` at `(5, 7)` (refuting strict `>`). -/
theorem theorem8_part2_equality_5_7 :
    c (5 * 7) = 91 ∧ c 5 * c 7 = 91 ∧ c (5 * 7) = c 5 * c 7 := by
  refine ⟨c_thirtyfive, ?_, ?_⟩
  · rw [c_five, c_seven]
  · rw [c_thirtyfive, c_five, c_seven]

/-- Check of the first non-exception `h = 12` mentioned in Table 3's caption. -/
theorem theorem8_h12_check :
    c (4 * 12) = 133 ∧ c 4 * c 12 = 145 ∧ c (4 * 12) < c 4 * c 12 := by
  refine ⟨c_fortyeight, ?_, ?_⟩
  · rw [c_four, c_twelve]
  · rw [c_fortyeight, c_four, c_twelve]; omega

/-- Uniform ratio bound `m / c_m ≤ 4 / 5` for all `m ≥ 4`. -/
lemma m_div_cm_le_four_fifths {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) / (c m : ℝ) ≤ 4 / 5 := by
  have hcm_pos : (0 : ℝ) < (c m : ℝ) := by exact_mod_cast c_pos (by omega)
  rw [div_le_iff₀ hcm_pos]
  by_cases hm4 : m = 4
  · subst hm4
    rw [c_four]
    norm_num
  · have hm5 : 5 ≤ m := by omega
    have hge : 2 * m - 3 ≤ c m := c_ge_two_mul_sub_three (by omega)
    have hgeR : 2 * (m : ℝ) - 3 ≤ (c m : ℝ) := by
      have : ((2 * m - 3 : ℕ) : ℝ) ≤ (c m : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    linarith

/-- Helper: `log(log(log(n^2))) / log(log(log n)) → 1` as `n → ∞`. -/
lemma tendsto_logloglog_sq_div :
    Tendsto (fun n : ℕ =>
      Real.log (Real.log (Real.log ((n : ℝ) ^ 2))) /
      Real.log (Real.log (Real.log (n : ℝ)))) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog3 : Tendsto (fun n : ℕ => Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog2
  -- Rewrite log(log(log(n^2))) = log(log(log n) + log 2) = log(log(log n)) + log(1 + log 2 / log(log n))
  have hratio_zero : Tendsto (fun n : ℕ => Real.log 2 / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog2
  have hlog1p : Tendsto (fun n : ℕ => Real.log (1 + Real.log 2 / Real.log (Real.log (n : ℝ))))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 + Real.log 2 / Real.log (Real.log (n : ℝ))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hratio_zero
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def, Real.log_one] using hcomp
  have hquot_zero : Tendsto (fun n : ℕ =>
      Real.log (1 + Real.log 2 / Real.log (Real.log (n : ℝ))) /
      Real.log (Real.log (Real.log (n : ℝ)))) atTop (nhds 0) :=
    hlog1p.div_atTop hlog3
  have htarget : Tendsto (fun n : ℕ =>
      1 + Real.log (1 + Real.log 2 / Real.log (Real.log (n : ℝ))) /
          Real.log (Real.log (Real.log (n : ℝ)))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hquot_zero
  refine htarget.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 1, hlog2.eventually_gt_atTop 1,
                  hlog3.eventually_gt_atTop 0, eventually_gt_atTop (16 : ℕ)] with n h1 h2 h3 hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by linarith
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog_sq : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by
    rw [Real.log_pow]; norm_num
  have hloglog_sq : Real.log (Real.log ((n : ℝ) ^ 2)) = Real.log (Real.log (n : ℝ)) + Real.log 2 := by
    rw [hlog_sq, Real.log_mul h2pos.ne' hlogn_pos.ne']
    ring
  have hfactor : Real.log (Real.log (n : ℝ)) + Real.log 2 =
      Real.log (Real.log (n : ℝ)) * (1 + Real.log 2 / Real.log (Real.log (n : ℝ))) := by
    field_simp [hlog2_pos.ne']
  have h1p_pos : (0 : ℝ) < 1 + Real.log 2 / Real.log (Real.log (n : ℝ)) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hlog3_sq : Real.log (Real.log (Real.log ((n : ℝ) ^ 2))) =
      Real.log (Real.log (Real.log (n : ℝ))) +
      Real.log (1 + Real.log 2 / Real.log (Real.log (n : ℝ))) := by
    rw [hloglog_sq, hfactor, Real.log_mul hlog2_pos.ne' h1p_pos.ne']
  rw [hlog3_sq, add_div, div_self h3.ne']

/-- **Theorem 8(3) (Rectified finiteness theorem for `4 ≤ m ≤ n`)**:
under Erdős's asymptotic `c_n ~ L · n · log log log n` (with `L = e^γ > 0`),
there exists `N_0` such that `c_{mn} < c_m c_n` for all `4 ≤ m ≤ n` with `n ≥ N_0`,
leaving at most finitely many exceptions. -/
theorem theorem8_part3_rectified_finiteness
    {L : ℝ} (hL : 0 < L)
    (hErdos : Tendsto (fun n : ℕ =>
      (c n : ℝ) / (L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))))) atTop (nhds 1)) :
    (∃ N0 : ℕ, ∀ m n : ℕ, 4 ≤ m → m ≤ n → N0 ≤ n → c (m * n) < c m * c n) ∧
    {p : ℕ × ℕ | 4 ≤ p.1 ∧ p.1 ≤ p.2 ∧ ¬(c (p.1 * p.2) < c p.1 * c p.2)}.Finite := by
  have hev_asymp : ∀ᶠ k in atTop,
      (0.95 : ℝ) ≤ (c k : ℝ) / (L * (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))) ∧
      (c k : ℝ) / (L * (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))) ≤ (1.05 : ℝ) := by
    have h1 := (tendsto_order.mp hErdos).1 (0.95 : ℝ) (by norm_num)
    have h2 := (tendsto_order.mp hErdos).2 (1.05 : ℝ) (by norm_num)
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨hk1.le, hk2.le⟩
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.log ((n : ℝ) ^ 2))) /
      Real.log (Real.log (Real.log (n : ℝ))) ≤ (1.05 : ℝ) := by
    have h := (tendsto_order.mp tendsto_logloglog_sq_div).2 (1.05 : ℝ) (by norm_num)
    filter_upwards [h] with n hn using hn.le
  have hlog3_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < Real.log (Real.log (Real.log (k : ℝ))) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_gt_atTop 0
  have hlog2_gt1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) < Real.log (Real.log (k : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 1
  have hcomb : ∀ᶠ k : ℕ in atTop,
      16 ≤ k ∧
      (0 : ℝ) < Real.log (Real.log (Real.log (k : ℝ))) ∧
      (1 : ℝ) < Real.log (Real.log (k : ℝ)) ∧
      ((0.95 : ℝ) ≤ (c k : ℝ) / (L * (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))) ∧
       (c k : ℝ) / (L * (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))) ≤ (1.05 : ℝ)) ∧
      Real.log (Real.log (Real.log ((k : ℝ) ^ 2))) /
      Real.log (Real.log (Real.log (k : ℝ))) ≤ (1.05 : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, hlog3_pos, hlog2_gt1, hev_asymp, hev_ratio] with
      k h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [eventually_atTop] at hcomb
  rcases hcomb with ⟨N0, hN0⟩
  have hmain : ∀ m n : ℕ, 4 ≤ m → m ≤ n → N0 ≤ n → c (m * n) < c m * c n := by
    intro m n hm hmn hnN0
    have hn_info := hN0 n hnN0
    have hmn_ge : N0 ≤ m * n := le_trans hnN0 (Nat.le_mul_of_pos_left n (by omega))
    have hmn_info := hN0 (m * n) hmn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hmn_pos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < m * n by nlinarith)
    have hcm_pos : (0 : ℝ) < (c m : ℝ) := by exact_mod_cast c_pos (by omega)
    have hcn_pos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos (by omega)
    have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog3n_pos : (0 : ℝ) < Real.log (Real.log (Real.log (n : ℝ))) := hn_info.2.1
    have hlog3mn_pos : (0 : ℝ) < Real.log (Real.log (Real.log ((m * n : ℕ) : ℝ))) := hmn_info.2.1
    have hcn_low : (0.95 : ℝ) * L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) ≤ (c n : ℝ) := by
      have h1 := hn_info.2.2.2.1.1
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hcmn_up : (c (m * n) : ℝ) ≤
        (1.05 : ℝ) * L * ((m * n : ℕ) : ℝ) * Real.log (Real.log (Real.log ((m * n : ℕ) : ℝ))) := by
      have h1 := hmn_info.2.2.2.1.2
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    -- Monotonicity: mn ≤ n^2 ⇒ log log log(mn) ≤ log log log(n^2)
    have hmn_le_sq : ((m * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : m * n ≤ n * n := Nat.mul_le_mul_right n hmn
      have h2 : ((m * n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [sq] using h2
    have hlog_mn_le : Real.log ((m * n : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log hmn_pos hmn_le_sq
    have hlog_mn_pos : (0 : ℝ) < Real.log ((m * n : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < m * n by nlinarith))
    have hlog2_mn_le : Real.log (Real.log ((m * n : ℕ) : ℝ)) ≤ Real.log (Real.log ((n : ℝ) ^ 2)) :=
      Real.log_le_log hlog_mn_pos hlog_mn_le
    have hlog2_mn_pos : (0 : ℝ) < Real.log (Real.log ((m * n : ℕ) : ℝ)) := by
      have hlt := hmn_info.2.2.1
      linarith
    have hlog3_mn_le : Real.log (Real.log (Real.log ((m * n : ℕ) : ℝ))) ≤
        Real.log (Real.log (Real.log ((n : ℝ) ^ 2))) :=
      Real.log_le_log hlog2_mn_pos hlog2_mn_le
    have hlog3_sq_le : Real.log (Real.log (Real.log ((n : ℝ) ^ 2))) ≤
        (1.05 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
      have h1 := hn_info.2.2.2.2
      rwa [div_le_iff₀ hlog3n_pos] at h1
    have hm_ratio := m_div_cm_le_four_fifths hm
    have hm_le : (m : ℝ) ≤ (4 : ℝ) / 5 * (c m : ℝ) := by
      rwa [div_le_iff₀ hcm_pos] at hm_ratio
    have hstrict : (c (m * n) : ℝ) < (c m : ℝ) * (c n : ℝ) := by
      have hchain1 : (c (m * n) : ℝ) ≤
          (1.05 : ℝ) * (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))) := by
        have h1 : Real.log (Real.log (Real.log ((m * n : ℕ) : ℝ))) ≤
            (1.05 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) :=
          le_trans hlog3_mn_le hlog3_sq_le
        have hcast : ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := by push_cast; ring
        have hcmn_up' : (c (m * n) : ℝ) ≤
            (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * Real.log (Real.log (Real.log ((m * n : ℕ) : ℝ))) := by
          simpa only [← hcast] using hcmn_up
        calc (c (m * n) : ℝ)
            ≤ (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * Real.log (Real.log (Real.log ((m * n : ℕ) : ℝ))) := hcmn_up'
          _ ≤ (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * ((1.05 : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) := by
              gcongr
          _ = (1.05 : ℝ) * (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))) := by ring
      have hchain2 :
          (1.05 : ℝ) * (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))) ≤
          ((4 : ℝ) / 5 * ((1.05 : ℝ) * (1.05 : ℝ)) / (0.95 : ℝ)) * ((c m : ℝ) * (c n : ℝ)) := by
        have hpos_rhs : (0 : ℝ) < L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by positivity
        have hprod_le : (m : ℝ) * (L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) ≤
            ((4 : ℝ) / 5 * (c m : ℝ)) * ((c n : ℝ) / (0.95 : ℝ)) := by
          apply mul_le_mul hm_le
          · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.95)]
            linarith
          · exact hpos_rhs.le
          · positivity
        calc (1.05 : ℝ) * (1.05 : ℝ) * L * ((m : ℝ) * (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))
            = (1.05 : ℝ) * (1.05 : ℝ) * ((m : ℝ) * (L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))))) := by ring
          _ ≤ (1.05 : ℝ) * (1.05 : ℝ) * (((4 : ℝ) / 5 * (c m : ℝ)) * ((c n : ℝ) / (0.95 : ℝ))) := by
              gcongr
          _ = ((4 : ℝ) / 5 * ((1.05 : ℝ) * (1.05 : ℝ)) / (0.95 : ℝ)) * ((c m : ℝ) * (c n : ℝ)) := by ring
      have hlt_one : (4 : ℝ) / 5 * ((1.05 : ℝ) * (1.05 : ℝ)) / (0.95 : ℝ) < 1 := by norm_num
      have hprod_pos : (0 : ℝ) < (c m : ℝ) * (c n : ℝ) := by positivity
      nlinarith
    exact_mod_cast hstrict
  refine ⟨⟨N0, hmain⟩, ?_⟩
  have hsub : {p : ℕ × ℕ | 4 ≤ p.1 ∧ p.1 ≤ p.2 ∧ ¬(c (p.1 * p.2) < c p.1 * c p.2)} ⊆
      ((Finset.range N0 ×ˢ Finset.range N0 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp
    rcases hp with ⟨hm, hmn, hnot⟩
    have hn_lt : p.2 < N0 := by
      by_contra hge
      have hge' : N0 ≤ p.2 := Nat.not_lt.mp hge
      exact hnot (hmain p.1 p.2 hm hmn hge')
    have hm_lt : p.1 < N0 := lt_of_le_of_lt hmn hn_lt
    simp [hm_lt, hn_lt]
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

end CyclicNumbers
