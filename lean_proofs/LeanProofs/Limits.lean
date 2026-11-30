import LeanProofs.Panaitopol
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Section 5: Proofs of the Vrba and Hassani limiting ratios (Theorem 10)

This file formally proves Conjectures 60 (Vrba) and 61 (Hassani) of Cohen [2025]
with 0 `sorry`, taking Erdős's asymptotic `c_n ~ L · n · log log log n` (with `L = e^γ > 0`)
and Cohen's Theorem 1 (`(c_1 + ... + c_n)/(n c_n) → 1/2`) as explicit hypotheses.
-/

namespace CyclicNumbers

open Filter Real

/-- Elementary Cesàro mean theorem: if `a_n → L`, then `(1/n) ∑_{j=1}^n a_j → L`. -/
lemma cesaro_mean {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (nhds L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, a j) / (n : ℝ)) atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (by linarith)
  let M : ℝ := ∑ j ∈ Finset.Icc 1 N, |a j - L|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max (N + 1) (max N₁ 1), fun n hn => ?_⟩
  have hnN : N < n := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) n) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hrew : (∑ j ∈ Finset.Icc 1 n, a j) / (n : ℝ) - L =
      (∑ j ∈ Finset.Icc 1 n, (a j - L)) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ L hn_pos.ne']
  rw [Real.dist_eq, hrew, abs_div, abs_of_pos hn_pos, hsplit, Finset.sum_union hdisj]
  have habs_le : |∑ j ∈ Finset.Icc 1 N, (a j - L) + ∑ j ∈ Finset.Icc (N + 1) n, (a j - L)| ≤
      M + ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ j ∈ Finset.Icc 1 N, (a j - L) + ∑ j ∈ Finset.Icc (N + 1) n, (a j - L)|
        ≤ |∑ j ∈ Finset.Icc 1 N, (a j - L)| + |∑ j ∈ Finset.Icc (N + 1) n, (a j - L)| :=
          abs_add_le _ _
      _ ≤ (∑ j ∈ Finset.Icc 1 N, |a j - L|) + (∑ j ∈ Finset.Icc (N + 1) n, |a j - L|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ M + ∑ _j ∈ Finset.Icc (N + 1) n, (ε / 2) := by
          gcongr with j hj
          have hjN : N ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          exact le_of_lt (by simpa [Real.dist_eq] using hN j hjN)
      _ = M + ((n - N : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Icc, show n + 1 - (N + 1) = n - N by omega, nsmul_eq_mul]
  have hpart1 : M / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hgt : 2 * M / ε < (n : ℝ) := lt_of_lt_of_le hN₁ hN1_le
    rw [div_lt_iff₀ hε] at hgt
    linarith
  have hpart2 : ((n - N : ℕ) : ℝ) * (ε / 2) / (n : ℝ) ≤ ε / 2 := by
    have hle : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n N
    rw [div_le_iff₀ hn_pos]
    nlinarith
  calc |∑ j ∈ Finset.Icc 1 N, (a j - L) + ∑ j ∈ Finset.Icc (N + 1) n, (a j - L)| / (n : ℝ)
      ≤ (M + ((n - N : ℕ) : ℝ) * (ε / 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_right habs_le hn_pos.le
    _ = M / (n : ℝ) + ((n - N : ℕ) : ℝ) * (ε / 2) / (n : ℝ) := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpart1 hpart2
    _ = ε := by ring

/-- Stirling-free proof via Cesàro that `log n - (1/n) ∑_{j=1}^n log j → 1`. -/
lemma tendsto_log_sub_avg_log :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) - (∑ j ∈ Finset.Icc 1 n, Real.log (j : ℝ)) / (n : ℝ))
      atTop (nhds 1) := by
  -- Define discrete differences d_k = k log k - (k-1) log(k-1) - log k = (k-1) log(1 + 1/(k-1)) → 1
  let d : ℕ → ℝ := fun k =>
    if k ≤ 1 then 0 else ((k : ℝ) - 1) * Real.log (1 + 1 / ((k : ℝ) - 1))
  have hd_tendsto : Tendsto d atTop (nhds 1) := by
    have hder : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 := h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa using h2
    rw [hasDerivAt_iff_tendsto_slope_zero] at hder
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) - 1)) atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsub : Tendsto (fun k : ℕ => (k : ℝ) - 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hsub
      · filter_upwards [eventually_ge_atTop 2] with k hk
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact div_ne_zero one_ne_zero (by linarith)
    have hcomp := hder.comp hinv
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
    simp only [Function.comp_apply, smul_eq_mul, add_zero, zero_add, Real.log_one, sub_zero, d,
               show ¬(k ≤ 1) by omega, ↓reduceIte, one_div, inv_inv]
  have hces := cesaro_mean hd_tendsto
  refine hces.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have htel : ∑ k ∈ Finset.Icc 1 n, d k =
      (n : ℝ) * Real.log (n : ℝ) - ∑ j ∈ Finset.Icc 1 n, Real.log (j : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => simp [d]
    | succ m hm ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hins, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hd_val : d (m + 1) = (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
        simp only [d, show ¬(m + 1 ≤ 1) by omega, ↓reduceIte]
        have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hsub]
        have hfrac : 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp [hm_pos.ne']
        rw [hfrac, Real.log_div hm1_pos.ne' hm_pos.ne']
      rw [hd_val]
      push_cast
      ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [htel, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']

/-- Helper: `(1/n) ∑_{j=300}^n (h(n) - h(j)) → 0` for `h(t) = log(log(log(log t)))`,
proved elementarily by splitting at `⌊√n⌋` (zero integrals required). -/
lemma tendsto_avg_h_diff_zero :
    let h : ℝ → ℝ := fun t => Real.log (Real.log (Real.log (Real.log t)))
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 300 n, (h n - h j)) / (n : ℝ)) atTop (nhds 0) := by
  intro h
  have hlog : Tendsto (fun t : ℝ => Real.log t) atTop atTop := Real.tendsto_log_atTop
  have hlog2 : Tendsto (fun t : ℝ => Real.log (Real.log t)) atTop atTop := hlog.comp hlog
  have hlog3 : Tendsto (fun t : ℝ => Real.log (Real.log (Real.log t))) atTop atTop := hlog.comp hlog2
  -- Show h(n) - h(⌊√n⌋) → 0 via log(log(log(n))) / log(log(log(⌊√n⌋))) → 1
  have hsqrt_atTop : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨M ^ 2, fun n hn => ?_⟩
    have : M ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by simpa [sq] using hn)
    exact le_trans hM (by exact_mod_cast this)
  have hdiff_sqrt : Tendsto (fun n : ℕ => h (n : ℝ) - h (Nat.sqrt n : ℝ)) atTop (nhds 0) := by
    -- Since n ≤ (Nat.sqrt n + 1)^2 ≤ 4 * (Nat.sqrt n)^2 for n ≥ 4,
    -- we use monotonicity and `h(4 m^2) - h(m) → 0`
    have hratio4 : Tendsto (fun m : ℕ =>
        Real.log (Real.log (Real.log (4 * (m : ℝ) ^ 2))) /
        Real.log (Real.log (Real.log (m : ℝ)))) atTop (nhds 1) := by
      have hlog_n : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
        hlog.comp tendsto_natCast_atTop_atTop
      have hlog2_n : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ))) atTop atTop :=
        hlog.comp hlog_n
      have hlog3_n : Tendsto (fun m : ℕ => Real.log (Real.log (Real.log (m : ℝ)))) atTop atTop :=
        hlog.comp hlog2_n
      -- log(4 m^2) = 2 log m + log 4 ≤ 3 log m for large m, so log log(4 m^2) ≤ log log m + log 3
      have hupper : Tendsto (fun m : ℕ =>
          1 + Real.log (1 + Real.log 3 / Real.log (Real.log (m : ℝ))) /
              Real.log (Real.log (Real.log (m : ℝ)))) atTop (nhds 1) := by
        have hz1 : Tendsto (fun m : ℕ => Real.log 3 / Real.log (Real.log (m : ℝ))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlog2_n
        have hz2 : Tendsto (fun m : ℕ => Real.log (1 + Real.log 3 / Real.log (Real.log (m : ℝ))))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun m : ℕ => 1 + Real.log 3 / Real.log (Real.log (m : ℝ))) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz1
          simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hz2.div_atTop hlog3_n)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [hlog_n.eventually_gt_atTop 2, hlog2_n.eventually_gt_atTop 1,
                        hlog3_n.eventually_gt_atTop 0, eventually_ge_atTop 16] with m h1 h2 h3 hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hle1 : (m : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
        have hle2 : Real.log (m : ℝ) ≤ Real.log (4 * (m : ℝ) ^ 2) := Real.log_le_log hm_pos hle1
        have hle3 : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (4 * (m : ℝ) ^ 2)) :=
          Real.log_le_log (by linarith) hle2
        have hle4 : Real.log (Real.log (Real.log (m : ℝ))) ≤
            Real.log (Real.log (Real.log (4 * (m : ℝ) ^ 2))) :=
          Real.log_le_log (by linarith) hle3
        exact (one_le_div h3).mpr hle4
      · filter_upwards [hlog_n.eventually_gt_atTop (Real.log 4), hlog2_n.eventually_gt_atTop 1,
                        hlog3_n.eventually_gt_atTop 0, eventually_ge_atTop 16] with m h1 h2 h3 hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have h4m2_pos : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
        have hlog_4m2 : Real.log (4 * (m : ℝ) ^ 2) ≤ 3 * Real.log (m : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; linarith
        have hlogm_pos : (0 : ℝ) < Real.log (m : ℝ) := lt_trans (Real.log_pos (by norm_num)) h1
        have hlog_4m2_pos : (0 : ℝ) < Real.log (4 * (m : ℝ) ^ 2) :=
          lt_of_lt_of_le hlogm_pos (Real.log_le_log hm_pos (by nlinarith))
        have hll_le : Real.log (Real.log (4 * (m : ℝ) ^ 2)) ≤
            Real.log (Real.log (m : ℝ)) + Real.log 3 := by
          calc Real.log (Real.log (4 * (m : ℝ) ^ 2))
              ≤ Real.log (3 * Real.log (m : ℝ)) := Real.log_le_log hlog_4m2_pos hlog_4m2
            _ = Real.log 3 + Real.log (Real.log (m : ℝ)) := Real.log_mul (by norm_num) hlogm_pos.ne'
            _ = Real.log (Real.log (m : ℝ)) + Real.log 3 := by ring
        have hll_pos : (0 : ℝ) < Real.log (Real.log (4 * (m : ℝ) ^ 2)) :=
          lt_of_lt_of_le (by linarith) (Real.log_le_log hlogm_pos
            (Real.log_le_log hm_pos (by nlinarith)))
        have hfac : Real.log (Real.log (m : ℝ)) + Real.log 3 =
            Real.log (Real.log (m : ℝ)) * (1 + Real.log 3 / Real.log (Real.log (m : ℝ))) := by
          field_simp [(show Real.log (Real.log (m : ℝ)) ≠ 0 by linarith)]
        have h1p_pos : (0 : ℝ) < 1 + Real.log 3 / Real.log (Real.log (m : ℝ)) := by
          have : 0 < Real.log 3 := Real.log_pos (by norm_num)
          positivity
        have hlll_le : Real.log (Real.log (Real.log (4 * (m : ℝ) ^ 2))) ≤
            Real.log (Real.log (Real.log (m : ℝ))) +
            Real.log (1 + Real.log 3 / Real.log (Real.log (m : ℝ))) := by
          calc Real.log (Real.log (Real.log (4 * (m : ℝ) ^ 2)))
              ≤ Real.log (Real.log (Real.log (m : ℝ)) + Real.log 3) :=
                Real.log_le_log hll_pos hll_le
            _ = Real.log (Real.log (Real.log (m : ℝ))) +
                Real.log (1 + Real.log 3 / Real.log (Real.log (m : ℝ))) := by
                rw [hfac, Real.log_mul (by linarith) h1p_pos.ne']
        rw [div_le_iff₀ h3]
        have hrew : (1 + Real.log (1 + Real.log 3 / Real.log (Real.log (m : ℝ))) /
            Real.log (Real.log (Real.log (m : ℝ)))) * Real.log (Real.log (Real.log (m : ℝ))) =
            Real.log (Real.log (Real.log (m : ℝ))) +
            Real.log (1 + Real.log 3 / Real.log (Real.log (m : ℝ))) := by
          field_simp [h3.ne']
        linarith
    have hlog_ratio4 : Tendsto (fun m : ℕ =>
        Real.log (Real.log (Real.log (Real.log (4 * (m : ℝ) ^ 2))) /
                  Real.log (Real.log (Real.log (m : ℝ))))) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio4
    have hsqrt_nat : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨M ^ 2, fun n hn => Nat.le_sqrt'.mpr (by simpa [sq] using hn)⟩
    have hup := hlog_ratio4.comp hsqrt_nat
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [hsqrt_atTop.eventually (hlog.eventually_gt_atTop 1),
                      hsqrt_atTop.eventually (hlog2.eventually_gt_atTop 1),
                      hsqrt_atTop.eventually (hlog3.eventually_gt_atTop 0),
                      eventually_ge_atTop 16] with n h1 h2 h3 hn
      have hsq_le : (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
      have hsq_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast (show 0 < Nat.sqrt n by
        have := Nat.le_sqrt'.mpr (show 4 ^ 2 ≤ n by omega); omega)
      have hle1 : Real.log (Nat.sqrt n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hsq_pos hsq_le
      have hle2 : Real.log (Real.log (Nat.sqrt n : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (by linarith) hle1
      have hle3 : Real.log (Real.log (Real.log (Nat.sqrt n : ℝ))) ≤
          Real.log (Real.log (Real.log (n : ℝ))) :=
        Real.log_le_log (by linarith) hle2
      have hle4 : h (Nat.sqrt n : ℝ) ≤ h (n : ℝ) := Real.log_le_log h3 hle3
      linarith
    · filter_upwards [hsqrt_atTop.eventually (hlog.eventually_gt_atTop 1),
                      hsqrt_atTop.eventually (hlog2.eventually_gt_atTop 1),
                      hsqrt_atTop.eventually (hlog3.eventually_gt_atTop 0),
                      eventually_ge_atTop 16] with n h1 h2 h3 hn
      have hn_le : (n : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) ^ 2 := by
        have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
        have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ 4 * (Nat.sqrt n * Nat.sqrt n) := by nlinarith
        have h3' : n ≤ 4 * (Nat.sqrt n * Nat.sqrt n) := le_trans (le_of_lt hlt) h2
        have h4' : (n : ℝ) ≤ ((4 * (Nat.sqrt n * Nat.sqrt n) : ℕ) : ℝ) := by exact_mod_cast h3'
        push_cast at h4'; linarith
      have hsq_le : (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
      have hsq_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast (show 0 < Nat.sqrt n by
        have := Nat.le_sqrt'.mpr (show 4 ^ 2 ≤ n by omega); omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
        lt_of_lt_of_le (by linarith) (Real.log_le_log hsq_pos hsq_le)
      have hlog2n_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) :=
        lt_of_lt_of_le (by linarith) (Real.log_le_log (by linarith) (Real.log_le_log hsq_pos hsq_le))
      have hlog3n_pos : (0 : ℝ) < Real.log (Real.log (Real.log (n : ℝ))) :=
        lt_of_lt_of_le h3 (Real.log_le_log (by linarith)
          (Real.log_le_log (by linarith) (Real.log_le_log hsq_pos hsq_le)))
      have hle_4 : h (n : ℝ) ≤ h (4 * (Nat.sqrt n : ℝ) ^ 2) := by
        apply Real.log_le_log hlog3n_pos
        apply Real.log_le_log hlog2n_pos
        apply Real.log_le_log hlogn_pos
        exact Real.log_le_log hn_pos hn_le
      have h3_4_pos : (0 : ℝ) < Real.log (Real.log (Real.log (4 * (Nat.sqrt n : ℝ) ^ 2))) :=
        lt_of_lt_of_le hlog3n_pos (Real.log_le_log hlog2n_pos
          (Real.log_le_log hlogn_pos (Real.log_le_log hn_pos hn_le)))
      have hdiv_eq : h (4 * (Nat.sqrt n : ℝ) ^ 2) - h (Nat.sqrt n : ℝ) =
          Real.log (Real.log (Real.log (Real.log (4 * (Nat.sqrt n : ℝ) ^ 2))) /
                    Real.log (Real.log (Real.log (Nat.sqrt n : ℝ)))) :=
        (Real.log_div h3_4_pos.ne' h3.ne').symm
      simp only [Function.comp_apply]
      linarith
  -- Helper: e ≤ 4 and e^e ≤ e^4 ≤ 256 < 300, hence log log log 300 > 0 and h is monotone on [300, ∞)
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at hhalf
    have hhalf_pos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hhalf hhalf_pos.le
      rw [inv_mul_cancel₀ hhalf_pos.ne'] at hmul
      linarith
    have h1eq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [hhalf_pos]
  have hexp_exp1 : Real.exp (Real.exp 1) < 300 := by
    have h1 : Real.exp (Real.exp 1) ≤ Real.exp 4 := Real.exp_le_exp.mpr hexp1_le4
    have h4eq : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hsq : Real.exp 1 * Real.exp 1 ≤ 16 := by nlinarith [Real.exp_pos 1]
    have h4le : Real.exp 4 ≤ 256 := by rw [h4eq]; nlinarith [Real.exp_pos 1]
    linarith
  have hlog300 : 1 < Real.log 300 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hlog2_300 : 0 < Real.log (Real.log 300) := Real.log_pos hlog300
  have hlog3_300 : 0 < Real.log (Real.log (Real.log 300)) := by
    have h1' : Real.exp 1 < Real.log 300 := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hexp_exp1
    exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1')
  have hmono : ∀ a b : ℕ, 300 ≤ a → a ≤ b → h (a : ℝ) ≤ h (b : ℝ) := by
    intro a b ha hab
    have haR : (300 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hloga : 1 < Real.log (a : ℝ) := lt_of_lt_of_le hlog300 (Real.log_le_log (by norm_num) haR)
    have hlog2a : 0 < Real.log (Real.log (a : ℝ)) := Real.log_pos hloga
    have hlog3a : 0 < Real.log (Real.log (Real.log (a : ℝ))) :=
      lt_of_lt_of_le hlog3_300 (Real.log_le_log hlog2_300
        (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) haR)))
    exact Real.log_le_log hlog3a (Real.log_le_log hlog2a
      (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) habR)))
  -- Show (Nat.sqrt n / n) * (h n - h 300) → 0
  have hhead_zero : Tendsto (fun n : ℕ => ((Nat.sqrt n : ℝ) / (n : ℝ)) * (h (n : ℝ) - h 300))
      atTop (nhds 0) := by
    have hlog_div : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + |h 300|) / Real.sqrt (n : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => |h 300| / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp tendsto_natCast_atTop_atTop)
      have h12 := h1.add h2
      simp only [add_zero] at h12
      refine h12.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.sqrt_eq_rpow, add_div]
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_ge_atTop 300] with n hn300
      have h300_lt : h 300 ≤ h (n : ℝ) := by simpa using hmono 300 n le_rfl hn300
      exact mul_nonneg (by positivity) (by linarith)
    · filter_upwards [hlog.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop 1,
                      hlog2.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop 1,
                      hlog3.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop 1,
                      eventually_ge_atTop 300] with n h1 h2 h3 hn300
      simp only [Function.comp_apply] at h1 h2 h3
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
        exact_mod_cast Nat.sqrt_le n
      have hquot_le : (Nat.sqrt n : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
        have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        rw [div_le_div_iff₀ hn_pos hsqrt_pos, one_mul]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith
      -- Bound h n ≤ log n since log t ≤ t for all t > 0
      have h_le_log : h (n : ℝ) ≤ Real.log (n : ℝ) := by
        have hle1 : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤
            Real.log (Real.log (Real.log (n : ℝ))) :=
          le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        have hle2 : Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log (Real.log (n : ℝ)) :=
          le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        have hle3 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        linarith
      have hdiff_le : h (n : ℝ) - h 300 ≤ Real.log (n : ℝ) + |h 300| := by
        have : -h 300 ≤ |h 300| := neg_le_abs (h 300)
        linarith
      have hdiff_nn : 0 ≤ h (n : ℝ) - h 300 := by
        have hle : h 300 ≤ h (n : ℝ) := by simpa using hmono 300 n le_rfl hn300
        linarith
      calc ((Nat.sqrt n : ℝ) / (n : ℝ)) * (h (n : ℝ) - h 300)
          ≤ (1 / Real.sqrt (n : ℝ)) * (Real.log (n : ℝ) + |h 300|) :=
            mul_le_mul hquot_le hdiff_le hdiff_nn (by positivity)
        _ = (Real.log (n : ℝ) + |h 300|) / Real.sqrt (n : ℝ) := by ring
  -- Combine head + tail via squeeze_zero'
  have hsum_zero : Tendsto (fun n : ℕ =>
      ((Nat.sqrt n : ℝ) / (n : ℝ)) * (h (n : ℝ) - h 300) + (h (n : ℝ) - h (Nat.sqrt n : ℝ)))
      atTop (nhds 0) := by
    simpa using hhead_zero.add hdiff_sqrt
  refine squeeze_zero' ?_ ?_ hsum_zero
  · filter_upwards [eventually_ge_atTop 300] with n hn
    apply div_nonneg _ (Nat.cast_nonneg n)
    exact Finset.sum_nonneg fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      linarith [hmono j n hj'.1 hj'.2]
  · filter_upwards [eventually_ge_atTop 90000] with n hn
    have hsq300 : 300 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
    have hsq_le : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    have hsplit : Finset.Icc 300 n = Finset.Icc 300 (Nat.sqrt n) ∪ Finset.Icc (Nat.sqrt n + 1) n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 300 (Nat.sqrt n)) (Finset.Icc (Nat.sqrt n + 1) n) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [hsplit, Finset.sum_union hdisj, add_div]
    have hpart1 : (∑ j ∈ Finset.Icc 300 (Nat.sqrt n), (h n - h j)) / (n : ℝ) ≤
        ((Nat.sqrt n : ℝ) / (n : ℝ)) * (h n - h 300) := by
      have hsum_le : ∑ j ∈ Finset.Icc 300 (Nat.sqrt n), (h n - h j) ≤
          (Nat.sqrt n : ℝ) * (h n - h 300) := by
        calc ∑ j ∈ Finset.Icc 300 (Nat.sqrt n), (h n - h j)
            ≤ ∑ _j ∈ Finset.Icc 300 (Nat.sqrt n), (h n - h 300) := by
              apply Finset.sum_le_sum; intro j hj
              have hm300 := hmono 300 j (by omega) (Finset.mem_Icc.mp hj).1
              norm_num at hm300
              linarith
          _ = ((Finset.Icc 300 (Nat.sqrt n)).card : ℝ) * (h n - h 300) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.sqrt n : ℝ) * (h n - h 300) := by
              have hcard : ((Finset.Icc 300 (Nat.sqrt n)).card : ℝ) ≤ (Nat.sqrt n : ℝ) := by
                have : (Finset.Icc 300 (Nat.sqrt n)).card ≤ Nat.sqrt n := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
              have hm300 := hmono 300 n (by omega) (by omega)
              norm_num at hm300
              have hnn : 0 ≤ h n - h 300 := by linarith
              exact mul_le_mul_of_nonneg_right hcard hnn
      rw [mul_comm ((Nat.sqrt n : ℝ) / (n : ℝ)), ← mul_div_assoc, mul_comm (h n - h 300)]
      exact div_le_div_of_nonneg_right hsum_le hn_pos.le
    have hpart2 : (∑ j ∈ Finset.Icc (Nat.sqrt n + 1) n, (h n - h j)) / (n : ℝ) ≤
        h n - h (Nat.sqrt n) := by
      have hsum_le : ∑ j ∈ Finset.Icc (Nat.sqrt n + 1) n, (h n - h j) ≤
          (n : ℝ) * (h n - h (Nat.sqrt n)) := by
        calc ∑ j ∈ Finset.Icc (Nat.sqrt n + 1) n, (h n - h j)
            ≤ ∑ _j ∈ Finset.Icc (Nat.sqrt n + 1) n, (h n - h (Nat.sqrt n)) := by
              apply Finset.sum_le_sum; intro j hj
              linarith [hmono (Nat.sqrt n) j hsq300 (by have := (Finset.mem_Icc.mp hj).1; omega)]
          _ = ((Finset.Icc (Nat.sqrt n + 1) n).card : ℝ) * (h n - h (Nat.sqrt n)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (h n - h (Nat.sqrt n)) := by
              have hcard : ((Finset.Icc (Nat.sqrt n + 1) n).card : ℝ) ≤ (n : ℝ) := by
                have : (Finset.Icc (Nat.sqrt n + 1) n).card ≤ n := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
              have hnn : 0 ≤ h n - h (Nat.sqrt n) := by linarith [hmono (Nat.sqrt n) n hsq300 hsq_le]
              exact mul_le_mul_of_nonneg_right hcard hnn
      rw [div_le_iff₀ hn_pos]
      linarith
    linarith

/-- **Theorem 10 (Part 1 — Resolution of Conjecture 60, Vrba analog)**:
under Erdős's asymptotic `c_n ~ L · n · log log log n` (`L = e^γ > 0`),
`c_n / (∏_{j=1}^n c_j)^{1/n} → e`. -/
theorem theorem10_vrba
    {L : ℝ} (hL : 0 < L)
    (hErdos : Tendsto (fun n : ℕ =>
      (c n : ℝ) / (L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))))) atTop (nhds 1)) :
    Tendsto (fun n : ℕ =>
      (c n : ℝ) / (∏ j ∈ Finset.Icc 1 n, (c j : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds (Real.exp 1)) := by
  let h : ℝ → ℝ := fun t => Real.log (Real.log (Real.log (Real.log t)))
  let η : ℕ → ℝ := fun j =>
    if j < 300 then 0
    else Real.log (c j : ℝ) - (Real.log L + Real.log (j : ℝ) + h j)
  have hη_zero : Tendsto η atTop (nhds 0) := by
    have hlog_erdos : Tendsto (fun n : ℕ =>
        Real.log ((c n : ℝ) / (L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))))))
        atTop (nhds 0) := by
      simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hErdos
    refine hlog_erdos.congr' ?_
    have hlog3_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.log (Real.log (Real.log (n : ℝ))) :=
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_gt_atTop 0
    filter_upwards [hlog3_pos, eventually_ge_atTop 300] with j hj3 hj300
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hcj_pos : (0 : ℝ) < (c j : ℝ) := by exact_mod_cast c_pos (by omega)
    simp only [η, show ¬(j < 300) by omega, ↓reduceIte, h]
    rw [Real.log_div hcj_pos.ne' (by positivity),
        Real.log_mul (by positivity) hj3.ne',
        Real.log_mul hL.ne' hj_pos.ne']
  -- Prefix error (1/n) * (299 log L + 299 h n + ∑_{j=1}^{299} (log j - log c_j)) → 0
  let C_pre : ℝ := 299 * Real.log L + ∑ j ∈ Finset.Icc (1 : ℕ) 299, (Real.log (j : ℝ) - Real.log (c j : ℝ))
  have hpre_zero : Tendsto (fun n : ℕ => (C_pre + 299 * h n) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => C_pre / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 299 * h n / (n : ℝ)) atTop (nhds 0) := by
      have hlog_div : Tendsto (fun n : ℕ => 299 * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        have hr := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
        simpa [Real.rpow_one, mul_div_assoc] using hr.const_mul 299
      refine squeeze_zero' ?_ ?_ hlog_div
      · filter_upwards [(Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_gt_atTop 1,
            eventually_ge_atTop 300] with n hn3 hn300
        simp only [Function.comp_apply] at hn3
        have : 0 ≤ h n := Real.log_nonneg hn3.le
        positivity
      · filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1,
            (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 1,
            (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_gt_atTop 1,
            eventually_ge_atTop 300] with n h1' h2' h3' hn300
        simp only [Function.comp_apply] at h1' h2' h3'
        have h_le : h n ≤ Real.log (n : ℝ) := by
          have a1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (Real.log (Real.log (n : ℝ))) by linarith)
          have a2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (Real.log (n : ℝ)) by linarith)
          have a3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (n : ℝ) by linarith)
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h12 := h1.add h2
    simp only [add_zero] at h12
    refine h12.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    ring
  -- Show E_n := log c_n - (1/n) ∑_{j=1}^n log c_j → 1
  have hE : Tendsto (fun n : ℕ =>
      Real.log (c n : ℝ) - (∑ j ∈ Finset.Icc 1 n, Real.log (c j : ℝ)) / (n : ℝ))
      atTop (nhds 1) := by
    have hces_η : Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, η j) / (n : ℝ)) atTop (nhds 0) :=
      cesaro_mean hη_zero
    have hsum_all := (((tendsto_log_sub_avg_log.add tendsto_avg_h_diff_zero).add
        (hη_zero.sub hces_η)).add hpre_zero)
    simp only [add_zero, sub_zero] at hsum_all
    refine hsum_all.congr' ?_
    filter_upwards [eventually_ge_atTop 300] with n hn300
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit : Finset.Icc 1 n = Finset.Icc (1 : ℕ) 299 ∪ Finset.Icc 300 n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) 299) (Finset.Icc 300 n) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hlog_cj : ∀ j ∈ Finset.Icc 300 n,
        Real.log (c j : ℝ) = Real.log L + Real.log (j : ℝ) + h j + η j := by
      intro j hj
      have hj300 : ¬(j < 300) := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [η, hj300, ↓reduceIte]
      ring
    have hlog_cn : Real.log (c n : ℝ) = Real.log L + Real.log (n : ℝ) + h n + η n :=
      hlog_cj n (Finset.mem_Icc.mpr ⟨hn300, le_rfl⟩)
    have hη_pre : ∑ j ∈ Finset.Icc (1 : ℕ) 299, η j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : j < 300 := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [η, this]
    have hsum_cj : ∑ j ∈ Finset.Icc 1 n, Real.log (c j : ℝ) =
        (∑ j ∈ Finset.Icc (1 : ℕ) 299, Real.log (c j : ℝ)) +
        ((n - 299 : ℕ) : ℝ) * Real.log L +
        (∑ j ∈ Finset.Icc 300 n, Real.log (j : ℝ)) +
        (∑ j ∈ Finset.Icc 300 n, h j) +
        (∑ j ∈ Finset.Icc 300 n, η j) := by
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_congr rfl hlog_cj]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                 show n + 1 - 300 = n - 299 by omega, nsmul_eq_mul]
      ring
    have hsum_log : ∑ j ∈ Finset.Icc 1 n, Real.log (j : ℝ) =
        (∑ j ∈ Finset.Icc (1 : ℕ) 299, Real.log (j : ℝ)) + (∑ j ∈ Finset.Icc 300 n, Real.log (j : ℝ)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hsum_η : ∑ j ∈ Finset.Icc 1 n, η j = ∑ j ∈ Finset.Icc 300 n, η j := by
      rw [hsplit, Finset.sum_union hdisj, hη_pre, zero_add]
    have hsum_h : ∑ j ∈ Finset.Icc 300 n, (h n - h j) =
        ((n - 299 : ℕ) : ℝ) * h n - ∑ j ∈ Finset.Icc 300 n, h j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 300 = n - 299 by omega, nsmul_eq_mul]
    have hn299 : ((n - 299 : ℕ) : ℝ) = (n : ℝ) - 299 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hpre_eq : C_pre = 299 * Real.log L +
        (∑ j ∈ Finset.Icc (1 : ℕ) 299, Real.log (j : ℝ)) -
        (∑ j ∈ Finset.Icc (1 : ℕ) 299, Real.log (c j : ℝ)) := by
      dsimp [C_pre]; rw [Finset.sum_sub_distrib]; ring
    rw [hlog_cn, hsum_cj, hsum_log, hsum_η, hsum_h, hn299, hpre_eq]
    field_simp [hn_pos.ne']
    ring
  -- Exponentiate E_n → 1 to get c_n / (∏ c_j)^{1/n} → e
  have hexp := (Real.continuous_exp.tendsto 1).comp hE
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcn_pos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos hn
  have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.Icc 1 n, (c j : ℝ) :=
    Finset.prod_pos fun j hj => by exact_mod_cast c_pos (Finset.mem_Icc.mp hj).1
  have hlog_prod : Real.log (∏ j ∈ Finset.Icc 1 n, (c j : ℝ)) =
      ∑ j ∈ Finset.Icc 1 n, Real.log (c j : ℝ) :=
    Real.log_prod fun j hj => (by exact_mod_cast (c_pos (Finset.mem_Icc.mp hj).1).ne')
  simp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log hcn_pos, ← hlog_prod,
      Real.rpow_def_of_pos hprod_pos, div_eq_mul_inv, one_div]
  ring_nf

/-- **Theorem 10 (Part 2 — Resolution of Conjecture 61, Hassani analog)**:
combining `theorem10_vrba` with Cohen's Theorem 1 (`(c_1 + ... + c_n)/(n c_n) → 1/2`). -/
theorem theorem10_hassani
    {L : ℝ} (hL : 0 < L)
    (hErdos : Tendsto (fun n : ℕ =>
      (c n : ℝ) / (L * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))))) atTop (nhds 1))
    (hMean : Tendsto (fun n : ℕ =>
      ((∑ j ∈ Finset.Icc 1 n, (c j : ℝ)) / (n : ℝ)) / (c n : ℝ)) atTop (nhds ((1 : ℝ) / 2))) :
    Tendsto (fun n : ℕ =>
      ((∑ j ∈ Finset.Icc 1 n, (c j : ℝ)) / (n : ℝ)) /
      (∏ j ∈ Finset.Icc 1 n, (c j : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds (Real.exp 1 / 2)) := by
  have hvrba := theorem10_vrba hL hErdos
  have hmul := hMean.mul hvrba
  have hlim : (1 : ℝ) / 2 * Real.exp 1 = Real.exp 1 / 2 := by ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcn_ne : (c n : ℝ) ≠ 0 := (by exact_mod_cast (c_pos hn).ne')
  field_simp [hcn_ne]

end CyclicNumbers
