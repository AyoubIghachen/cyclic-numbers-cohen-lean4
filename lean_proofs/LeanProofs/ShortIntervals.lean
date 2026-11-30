import LeanProofs.Lemma1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Section 2: Short-interval cyclic numbers and Corollary 4 (Theorem 2 & Corollary 4)

Taking only the pure sieve-survivor lower bound of Iwaniec and Laborde (1981) and Laborde (1979)
as an explicit hypothesis, we formally prove the combinatorial partition into cyclic numbers and
`N2Star`, combine it with our 100%-proved `lemma1_noncyclic_P2`, and formally deduce:
- **Theorem 2**: `κ₀ x^{0.45} / log x` cyclic numbers in `(x - x^{0.45}, x]`, and
  `c_{n+1} - c_n < c_{n+1}^{0.45} < 2 c_n^{0.45}` for all sufficiently large `n`.
- **Corollary 4 (parts 1–5)**: Conjectures 46 (for all `t ∈ (0, 0.55)`), 47 (general),
  49 (general), 24 (`k`-fold Brocard), and asymptotic resolutions of Conjectures 6, 7,
  19 (existence), 20 (cyclic-cyclic existential), 23, 25, 44, and 50.
-/

namespace CyclicNumbers

open Filter Real

/-- Cyclic numbers in `(x - H, x]`. -/
noncomputable def CyclicSetInIoc (x H : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun (m : ℕ) =>
    x - H < (m : ℝ) ∧ (m : ℝ) ≤ x ∧ IsCyclicNum m

/-- Number of cyclic numbers in `(x - H, x]`. -/
noncomputable def CyclicCountInIoc (x H : ℝ) : ℕ :=
  (CyclicSetInIoc x H).card

/-- Pure sieve survivor set from Iwaniec–Laborde (1981) and Laborde (1979):
integers `m ∈ (x - H, x]` with `P^-(m) ≥ z` that are either non-squarefree or satisfy `Ω(m) ≤ 2`.
This definition makes zero reference to `IsCyclicNum` or `N2Star`. -/
noncomputable def SieveSurvivorsSet (x H z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun (m : ℕ) =>
    x - H < (m : ℝ) ∧ (m : ℝ) ≤ x ∧ z ≤ (m.minFac : ℝ) ∧
      (¬Squarefree m ∨ m.primeFactorsList.length ≤ 2)

/-- Cardinality of the Iwaniec–Laborde sieve survivor set. -/
noncomputable def SieveSurvivorsCount (x H z : ℝ) : ℕ :=
  (SieveSurvivorsSet x H z).card

/-- Combinatorial partition: every sieve survivor in `(x - H, x]` with `P^-(m) ≥ z`
is either cyclic or belongs to `N2StarSet x H z` (using `isCyclicNum_one` and `prime_isCyclicNum`). -/
lemma sieveSurvivors_le_cyclic_add_N2Star (x H z : ℝ) :
    SieveSurvivorsCount x H z ≤ CyclicCountInIoc x H + N2Star x H z := by
  have hsub : SieveSurvivorsSet x H z ⊆ CyclicSetInIoc x H ∪ N2StarSet x H z := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hI, hgt, hle, hmin, hcond⟩
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hI).1
    by_cases hcyc : IsCyclicNum m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hgt, hle, hcyc⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hgt, hle, hmin, ?_⟩)
      by_cases hsq : Squarefree m
      · right
        refine ⟨hsq, hcyc, ?_⟩
        have hlen_le : m.primeFactorsList.length ≤ 2 := by
          rcases hcond with hnsq | hlen
          · exact absurd hsq hnsq
          · exact hlen
        match hlist : m.primeFactorsList with
        | [] =>
          have hprod := Nat.prod_primeFactorsList hm_pos.ne'
          rw [hlist, List.prod_nil] at hprod
          exact absurd (hprod ▸ isCyclicNum_one) hcyc
        | [p] =>
          have hprod := Nat.prod_primeFactorsList hm_pos.ne'
          rw [hlist, List.prod_singleton] at hprod
          have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
          exact absurd (hprod ▸ prime_isCyclicNum hp) hcyc
        | [_, _] => rfl
        | _ :: _ :: _ :: _ =>
          rw [hlist] at hlen_le
          simp at hlen_le
      · exact Or.inl hsq
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Helper: `x^α / (x^β / log x) → 0` whenever `α < β`. -/
lemma tendsto_rpow_div_rpow_div_log_zero {α β : ℝ} (hαβ : α < β) :
    Tendsto (fun x : ℝ => x ^ α / (x ^ β / Real.log x)) atTop (nhds 0) := by
  have hpos : 0 < β - α := by linarith
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (β - α)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hsub : x ^ α / x ^ β = (x ^ (β - α))⁻¹ := by
    rw [← Real.rpow_sub hx0, ← Real.rpow_neg hx0.le]
    congr 1; ring
  calc Real.log x / x ^ (β - α)
      = Real.log x * (x ^ (β - α))⁻¹ := div_eq_mul_inv _ _
    _ = Real.log x * (x ^ α / x ^ β) := by rw [hsub]
    _ = x ^ α / (x ^ β / Real.log x) := by rw [div_div_eq_mul_div]; ring

/-- Helper: `x^α / log x → ∞` for any `α > 0`. -/
lemma tendsto_rpow_div_log_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => x ^ α / Real.log x) atTop atTop := by
  have hzero : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hpos_ev : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x ^ α := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) α)
  have hnhds : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hpos_ev
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero hnhds
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  simp [inv_div]

/-- **Theorem 2 (Part 1)**: Taking only the pure Iwaniec–Laborde (1981) + Laborde (1979)
sieve lower bound on `SieveSurvivorsCount`, we formally prove the partition into cyclic
numbers and `N2Star`, subtract our proved Lemma 1, and deduce at least `κ₀ x^{0.45} / log x`
cyclic numbers in `(x - x^{0.45}, x]` for all sufficiently large `x`. -/
theorem theorem2_short_interval_count
    (hIL : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ᶠ x : ℝ in atTop,
      κ₁ * x ^ (0.45 : ℝ) / Real.log x ≤
        (SieveSurvivorsCount x (x ^ (0.45 : ℝ)) (x ^ (0.09 : ℝ)) : ℝ)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ᶠ x : ℝ in atTop,
      κ₀ * x ^ (0.45 : ℝ) / Real.log x ≤ (CyclicCountInIoc x (x ^ (0.45 : ℝ)) : ℝ) := by
  rcases hIL with ⟨κ₁, hκ₁, hIL_ev⟩
  refine ⟨κ₁ / 2, by linarith, ?_⟩
  -- Show N2Star x (x^0.45) (x^0.09) ≤ (κ₁ / 2) * x^0.45 / log x eventually
  have h1 : Tendsto (fun x : ℝ => x ^ (0.36 : ℝ) / (x ^ (0.45 : ℝ) / Real.log x)) atTop (nhds 0) :=
    tendsto_rpow_div_rpow_div_log_zero (by norm_num)
  have h2 : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 3) / (x ^ (0.45 : ℝ) / Real.log x)) atTop (nhds 0) :=
    tendsto_rpow_div_rpow_div_log_zero (by norm_num)
  have h3 : Tendsto (fun x : ℝ => x ^ ((0.45 : ℝ) - (1 : ℝ) / 3) / (x ^ (0.45 : ℝ) / Real.log x))
      atTop (nhds 0) :=
    tendsto_rpow_div_rpow_div_log_zero (by norm_num)
  have hsum_zero : Tendsto (fun x : ℝ =>
      (4 * x ^ (0.36 : ℝ) + 4 * x ^ ((1 : ℝ) / 3) + 4 * x ^ ((0.45 : ℝ) - (1 : ℝ) / 3)) /
      (x ^ (0.45 : ℝ) / Real.log x)) atTop (nhds 0) := by
    have hcomb := ((h1.const_mul 4).add (h2.const_mul 4)).add (h3.const_mul 4)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    ring
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (4 * x ^ (0.36 : ℝ) + 4 * x ^ ((1 : ℝ) / 3) + 4 * x ^ ((0.45 : ℝ) - (1 : ℝ) / 3)) /
      (x ^ (0.45 : ℝ) / Real.log x) < κ₁ / 2 :=
    (tendsto_order.mp hsum_zero).2 (κ₁ / 2) (by linarith)
  have hz2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (0.09 : ℝ) := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.09)).eventually_ge_atTop (2 : ℝ)
    exact h
  have hH_le : ∀ᶠ x : ℝ in atTop, x ^ (0.45 : ℝ) ≤ x / 2 := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.55)).eventually_ge_atTop (2 : ℝ)
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hxpos : (0 : ℝ) < x := by linarith
    have hprod : x ^ (0.45 : ℝ) * x ^ (0.55 : ℝ) = x := by
      rw [← Real.rpow_add hxpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hxpos (0.45 : ℝ)]
  filter_upwards [hIL_ev, hsmall, hz2, hH_le, eventually_ge_atTop (10 : ℝ)] with
    x hxIL hxsmall hxz hxH hx10
  have hxpos : (0 : ℝ) < x := by linarith
  have hH1 : (1 : ℝ) ≤ x ^ (0.45 : ℝ) := by
    have : (1 : ℝ) ^ (0.45 : ℝ) ≤ x ^ (0.45 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    simpa using this
  have hlem := lemma1_noncyclic_P2 hx10 hH1 hxH hxz
  have hrew1 : 4 * x ^ (0.45 : ℝ) / x ^ (0.09 : ℝ) = 4 * x ^ (0.36 : ℝ) := by
    rw [mul_div_assoc, ← Real.rpow_sub hxpos]
    norm_num
  have hrew2 : 4 * x ^ (0.45 : ℝ) * x ^ (-(1 : ℝ) / 3) = 4 * x ^ ((0.45 : ℝ) - (1 : ℝ) / 3) := by
    rw [mul_assoc, ← Real.rpow_add hxpos]
    congr 2; ring
  rw [hrew1, hrew2] at hlem
  have hlogpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hdenpos : (0 : ℝ) < x ^ (0.45 : ℝ) / Real.log x :=
    div_pos (Real.rpow_pos_of_pos hxpos _) hlogpos
  have hN2_le : (N2Star x (x ^ (0.45 : ℝ)) (x ^ (0.09 : ℝ)) : ℝ) ≤
      (κ₁ / 2) * (x ^ (0.45 : ℝ) / Real.log x) := by
    rw [div_lt_iff₀ hdenpos] at hxsmall
    linarith
  have hpart : (SieveSurvivorsCount x (x ^ (0.45 : ℝ)) (x ^ (0.09 : ℝ)) : ℝ) ≤
      (CyclicCountInIoc x (x ^ (0.45 : ℝ)) : ℝ) +
      (N2Star x (x ^ (0.45 : ℝ)) (x ^ (0.09 : ℝ)) : ℝ) := by
    exact_mod_cast sieveSurvivors_le_cyclic_add_N2Star x (x ^ (0.45 : ℝ)) (x ^ (0.09 : ℝ))
  have hrew3 : κ₁ * x ^ (0.45 : ℝ) / Real.log x = κ₁ * (x ^ (0.45 : ℝ) / Real.log x) := by ring
  have hrew4 : κ₁ / 2 * x ^ (0.45 : ℝ) / Real.log x = (κ₁ / 2) * (x ^ (0.45 : ℝ) / Real.log x) := by ring
  linarith

/-- Helper: `c n → ∞` as `n → ∞`. -/
lemma tendsto_c_atTop : Tendsto (fun n : ℕ => (c n : ℝ)) atTop atTop := by
  have hge : ∀ n : ℕ, 3 ≤ n → (n : ℝ) ≤ (c n : ℝ) := by
    intro n hn
    have h1 := c_ge_two_mul_sub_three hn
    have h2 : n ≤ c n := by omega
    exact_mod_cast h2
  exact tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 3] with n hn using hge n hn)
    tendsto_natCast_atTop_atTop

/-- **Theorem 2 (Part 2)**: For all sufficiently large `n`,
`c_{n+1} - c_n < c_{n+1}^{0.45} < 2 c_n^{0.45}`. -/
theorem theorem2_gap_bound
    (hCount : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ᶠ x : ℝ in atTop,
      κ₀ * x ^ (0.45 : ℝ) / Real.log x ≤ (CyclicCountInIoc x (x ^ (0.45 : ℝ)) : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (c (n + 1) : ℝ) - (c n : ℝ) < (c (n + 1) : ℝ) ^ (0.45 : ℝ) ∧
      (c (n + 1) : ℝ) ^ (0.45 : ℝ) < 2 * (c n : ℝ) ^ (0.45 : ℝ) := by
  rcases hCount with ⟨κ₀, hκ₀, hCount_ev⟩
  have hge2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ κ₀ * x ^ (0.45 : ℝ) / Real.log x := by
    have h := (tendsto_rpow_div_log_atTop (by norm_num : (0 : ℝ) < 0.45)).const_mul_atTop hκ₀
    have h' := h.eventually_ge_atTop (2 : ℝ)
    filter_upwards [h'] with x hx
    simpa [mul_div_assoc] using hx
  have hcomb : ∀ᶠ x : ℝ in atTop, 2 ≤ CyclicCountInIoc x (x ^ (0.45 : ℝ)) := by
    filter_upwards [hCount_ev, hge2] with x hx1 hx2
    have hle : (2 : ℝ) ≤ (CyclicCountInIoc x (x ^ (0.45 : ℝ)) : ℝ) := le_trans hx2 hx1
    exact_mod_cast hle
  have hc_succ : Tendsto (fun n : ℕ => (c (n + 1) : ℝ)) atTop atTop :=
    tendsto_c_atTop.comp (tendsto_add_atTop_nat 1)
  have hev_n := hc_succ.eventually hcomb
  filter_upwards [hev_n, eventually_ge_atTop 2] with n hn_cnt hn2
  constructor
  · -- At least 2 cyclic numbers in `(c_{n+1} - c_{n+1}^{0.45}, c_{n+1}]` ⇒ one is `< c_{n+1}`, hence `≤ c_n`
    let S : Finset ℕ := (Finset.Icc 1 ⌊(c (n + 1) : ℝ)⌋₊).filter fun (m : ℕ) =>
      (c (n + 1) : ℝ) - (c (n + 1) : ℝ) ^ (0.45 : ℝ) < (m : ℝ) ∧
      (m : ℝ) ≤ (c (n + 1) : ℝ) ∧ IsCyclicNum m
    have hScard2 : 2 ≤ S.card := by simpa [CyclicCountInIoc, CyclicSetInIoc, S] using hn_cnt
    have hScard : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hScard
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have h_exists_lt : ∃ m ∈ S, m < c (n + 1) := by
      have hale : a ≤ c (n + 1) := by exact_mod_cast ha'.2.2.1
      have hble : b ≤ c (n + 1) := by exact_mod_cast hb'.2.2.1
      by_cases h : a < c (n + 1)
      · exact ⟨a, ha, h⟩
      · have haeq : a = c (n + 1) := by omega
        exact ⟨b, hb, by omega⟩
    rcases h_exists_lt with ⟨m, hmS, hmlt⟩
    have hm' := Finset.mem_filter.mp hmS
    have hm_le_cn : m ≤ c n := by
      by_contra hgt
      have hgt' : c n < m := Nat.not_le.mp hgt
      have hle := c_succ_le_of_isCyclicNum (by omega) hm'.2.2.2 hgt'
      omega
    have hm_le_cnR : (m : ℝ) ≤ (c n : ℝ) := by exact_mod_cast hm_le_cn
    linarith [hm'.2.1]
  · -- Bertrand's postulate: `c_{n+1} < 2 c_n` ⇒ `c_{n+1}^{0.45} < 2^{0.45} c_n^{0.45} < 2 c_n^{0.45}`
    have hbert : (c (n + 1) : ℝ) < 2 * (c n : ℝ) := by
      exact_mod_cast c_succ_lt_two_mul hn2
    have hcn_pos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos (by omega)
    have hpow : (c (n + 1) : ℝ) ^ (0.45 : ℝ) < (2 * (c n : ℝ)) ^ (0.45 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hbert (by norm_num)
    rw [Real.mul_rpow (by norm_num) hcn_pos.le] at hpow
    have h2pow : (2 : ℝ) ^ (0.45 : ℝ) < 2 := by
      have h1 : (2 : ℝ) ^ (0.45 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      simpa using h1
    nlinarith [Real.rpow_pos_of_pos hcn_pos (0.45 : ℝ)]

/-! ### Corollary 4: All five parts -/

/-- **Corollary 4(1) (Conjecture 46, strengthened to `t ∈ (0, 0.55)`)**. -/
theorem cor4_1_conj46
    (hGap : ∀ᶠ n : ℕ in atTop,
      (c (n + 1) : ℝ) - (c n : ℝ) < (c (n + 1) : ℝ) ^ (0.45 : ℝ) ∧
      (c (n + 1) : ℝ) ^ (0.45 : ℝ) < 2 * (c n : ℝ) ^ (0.45 : ℝ))
    {t : ℝ} (ht0 : 0 < t) (ht55 : t < 0.55) :
    Tendsto (fun n : ℕ => (c (n + 1) : ℝ) ^ t - (c n : ℝ) ^ t) atTop (nhds 0) := by
  have hup_zero : Tendsto (fun n : ℕ => 2 * t * (c n : ℝ) ^ (t - 0.55)) atTop (nhds 0) := by
    have hr := (tendsto_rpow_neg_atTop (by linarith : 0 < -(t - 0.55))).comp tendsto_c_atTop
    have hr' : Tendsto (fun n : ℕ => (c n : ℝ) ^ (t - 0.55)) atTop (nhds 0) := by
      simpa [Function.comp_def, neg_neg] using hr
    simpa using hr'.const_mul (2 * t)
  refine squeeze_zero' ?_ ?_ hup_zero
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlt : (c n : ℝ) < (c (n + 1) : ℝ) := by exact_mod_cast c_strictMono hn (by omega)
    have hpow := Real.rpow_lt_rpow (by positivity) hlt ht0
    linarith
  · filter_upwards [hGap, eventually_ge_atTop 1] with n hgn hn
    have hcn_pos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos hn
    have hlt : (c n : ℝ) < (c (n + 1) : ℝ) := by exact_mod_cast c_strictMono hn (by omega)
    have hcont : ContinuousOn (fun u : ℝ => u ^ t) (Set.Icc (c n : ℝ) (c (n + 1) : ℝ)) := by
      intro u hu
      exact (Real.continuousAt_rpow_const u t (Or.inl (by linarith [hu.1]))).continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ioo (c n : ℝ) (c (n + 1) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ t) (t * u ^ (t - 1)) u := by
      intro u hu
      exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ t)
      (fun u => t * u ^ (t - 1)) hlt hcont hderiv
    have hξ_pos : (0 : ℝ) < ξ := by linarith [hξ.1]
    have hpow_le : ξ ^ (t - 1) ≤ (c n : ℝ) ^ (t - 1) := by
      rw [show t - 1 = -(1 - t) by ring, Real.rpow_neg hξ_pos.le, Real.rpow_neg hcn_pos.le]
      have h1t : 0 < 1 - t := by linarith
      exact inv_anti₀ (Real.rpow_pos_of_pos hcn_pos _)
        (Real.rpow_le_rpow hcn_pos.le hξ.1.le h1t.le)
    have hdiff_eq : (c (n + 1) : ℝ) ^ t - (c n : ℝ) ^ t =
        (t * ξ ^ (t - 1)) * ((c (n + 1) : ℝ) - (c n : ℝ)) := by
      rw [eq_div_iff (by linarith : (c (n + 1) : ℝ) - (c n : ℝ) ≠ 0)] at hslope
      linarith
    have hgap_lt : (c (n + 1) : ℝ) - (c n : ℝ) < 2 * (c n : ℝ) ^ (0.45 : ℝ) :=
      lt_trans hgn.1 hgn.2
    have hcomb_pow : (c n : ℝ) ^ (t - 1) * (c n : ℝ) ^ (0.45 : ℝ) = (c n : ℝ) ^ (t - 0.55) := by
      rw [← Real.rpow_add hcn_pos]; congr 1; ring
    calc (c (n + 1) : ℝ) ^ t - (c n : ℝ) ^ t
        = (t * ξ ^ (t - 1)) * ((c (n + 1) : ℝ) - (c n : ℝ)) := hdiff_eq
      _ ≤ (t * (c n : ℝ) ^ (t - 1)) * (2 * (c n : ℝ) ^ (0.45 : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hpow_le ht0.le
          · exact hgap_lt.le
          · linarith
          · positivity
      _ = 2 * t * ((c n : ℝ) ^ (t - 1) * (c n : ℝ) ^ (0.45 : ℝ)) := by ring
      _ = 2 * t * (c n : ℝ) ^ (t - 0.55) := by rw [hcomb_pow]

/-- **Corollary 4(2) (Conjecture 47, Visser general assertion)** for all `ε > 0`. -/
theorem cor4_2_conj47
    (hGap : ∀ᶠ n : ℕ in atTop,
      (c (n + 1) : ℝ) - (c n : ℝ) < (c (n + 1) : ℝ) ^ (0.45 : ℝ) ∧
      (c (n + 1) : ℝ) ^ (0.45 : ℝ) < 2 * (c n : ℝ) ^ (0.45 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n > N, Real.sqrt (c (n + 1)) - Real.sqrt (c n) < ε := by
  have hlim := cor4_1_conj46 hGap (t := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hev := (tendsto_order.mp hlim).2 ε hε
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  simpa [Real.sqrt_eq_rpow] using h1

/-- **Corollary 4(3) (Conjecture 49, KMSZ general assertion)** for all `k : ℤ`. -/
theorem cor4_3_conj49
    (hGap : ∀ᶠ n : ℕ in atTop,
      (c (n + 1) : ℝ) - (c n : ℝ) < (c (n + 1) : ℝ) ^ (0.45 : ℝ) ∧
      (c (n + 1) : ℝ) ^ (0.45 : ℝ) < 2 * (c n : ℝ) ^ (0.45 : ℝ))
    (k : ℤ) :
    ∃ N : ℕ, ∀ n > N, (c (n + 1) : ℝ) - (c n : ℝ) < Real.sqrt (c n) + (k : ℝ) := by
  have hratio : Tendsto (fun n : ℕ => 2 * (c n : ℝ) ^ (-0.05 : ℝ)) atTop (nhds 0) := by
    have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.05)).comp tendsto_c_atTop
    simpa using hr.const_mul 2
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (c n)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp tendsto_c_atTop |> fun h => by
      simpa [Function.comp_def, Real.sqrt_eq_rpow] using h
  have hev : ∀ᶠ n : ℕ in atTop,
      2 * (c n : ℝ) ^ (0.45 : ℝ) < Real.sqrt (c n) + (k : ℝ) := by
    filter_upwards [(tendsto_order.mp hratio).2 (1 / 2 : ℝ) (by norm_num),
                    hsqrt.eventually_gt_atTop (2 * |((k : ℤ) : ℝ)| + 1),
                    eventually_ge_atTop 1] with n hr hs hn
    have hcn_pos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos hn
    have hsplit : (c n : ℝ) ^ (0.45 : ℝ) = Real.sqrt (c n) * (c n : ℝ) ^ (-0.05 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hcn_pos]; norm_num
    have h1 : 2 * (c n : ℝ) ^ (0.45 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (c n) := by
      rw [hsplit]
      have hsp : (0 : ℝ) < Real.sqrt (c n) := Real.sqrt_pos.mpr hcn_pos
      nlinarith
    have hk_le : -(k : ℝ) ≤ |(k : ℝ)| := neg_le_abs (k : ℝ)
    linarith
  have hcomb : ∀ᶠ n : ℕ in atTop,
      (c (n + 1) : ℝ) - (c n : ℝ) < Real.sqrt (c n) + (k : ℝ) := by
    filter_upwards [hGap, hev] with n hgn h2
    linarith [hgn.1, hgn.2]
  rw [eventually_atTop] at hcomb
  rcases hcomb with ⟨N, hN⟩
  exact ⟨N, fun n hn => hN n (by omega)⟩

/-- Helper: if `(X - X^{0.45}, X] ⊆ (a, b)` for naturals `a < b`, then
`CyclicCountInIoc X (X^{0.45}) ≤ ((Finset.Ioo a b).filter IsCyclicNum).card`. -/
lemma cyclicCount_le_Ioo {X : ℝ} {a b : ℕ}
    (hleft : (a : ℝ) ≤ X - X ^ (0.45 : ℝ)) (hright : X < (b : ℝ)) :
    CyclicCountInIoc X (X ^ (0.45 : ℝ)) ≤ ((Finset.Ioo a b).filter IsCyclicNum).card := by
  apply Finset.card_le_card
  intro m hm
  rcases Finset.mem_filter.mp hm with ⟨_, hgt, hle, hcyc⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hcyc⟩
  · have : (a : ℝ) < (m : ℝ) := lt_of_le_of_lt hleft hgt
    exact_mod_cast this
  · have : (m : ℝ) < (b : ℝ) := lt_of_le_of_lt hle hright
    exact_mod_cast this

/-- **Corollary 4(4) (Conjecture 24, `k`-fold Brocard analog for cyclics)**. -/
theorem cor4_4_conj24
    (hCount : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ᶠ x : ℝ in atTop,
      κ₀ * x ^ (0.45 : ℝ) / Real.log x ≤ (CyclicCountInIoc x (x ^ (0.45 : ℝ)) : ℝ))
    (k : ℕ) :
    ∃ NB : ℕ, 1 ≤ NB ∧ ∀ n ≥ NB, k ≤ ((Finset.Ioo (c n ^ 2) (c (n + 1) ^ 2)).filter IsCyclicNum).card := by
  rcases hCount with ⟨κ₀, hκ₀, hCount_ev⟩
  have hX_tendsto : Tendsto (fun n : ℕ => ((c (n + 1) : ℝ) ^ 2 - 1)) atTop atTop := by
    have hsq : Tendsto (fun n : ℕ => (c (n + 1) : ℝ) ^ 2) atTop atTop := by
      have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_c_atTop.comp (tendsto_add_atTop_nat 1))
      exact h
    exact hsq.atTop_add tendsto_const_nhds
  have hcnt_tendsto : Tendsto (fun x : ℝ => κ₀ * x ^ (0.45 : ℝ) / Real.log x) atTop atTop := by
    have h := (tendsto_rpow_div_log_atTop (by norm_num : (0 : ℝ) < 0.45)).const_mul_atTop hκ₀
    simpa [mul_div_assoc] using h
  have hsmall_gap : Tendsto (fun n : ℕ => (2 : ℝ) ^ (0.9 : ℝ) * (c n : ℝ) ^ (-0.1 : ℝ)) atTop (nhds 0) := by
    have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.1)).comp tendsto_c_atTop
    simpa using hr.const_mul ((2 : ℝ) ^ (0.9 : ℝ))
  have hev : ∀ᶠ n : ℕ in atTop,
      k ≤ ((Finset.Ioo (c n ^ 2) (c (n + 1) ^ 2)).filter IsCyclicNum).card := by
    filter_upwards [hX_tendsto.eventually hCount_ev,
                    hX_tendsto.eventually (hcnt_tendsto.eventually_ge_atTop (k : ℝ)),
                    hX_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
                    (tendsto_order.mp hsmall_gap).2 (1 : ℝ) (by norm_num),
                    eventually_ge_atTop 3] with n hXc hXk hX1 hsg hn3
    have hcn_pos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos (by omega)
    have hodd_n := c_odd hn3
    have hodd_n1 := c_odd (by omega : 3 ≤ n + 1)
    have hlt := c_strictMono (by omega : 1 ≤ n) (by omega : n < n + 1)
    have hge2 : c n + 2 ≤ c (n + 1) := by
      rcases hodd_n with ⟨a, ha⟩
      rcases hodd_n1 with ⟨b, hb⟩
      omega
    have hsq_diff : (c n : ℝ) ^ 2 + 4 * (c n : ℝ) + 4 ≤ (c (n + 1) : ℝ) ^ 2 := by
      have h1 : (c n : ℝ) + 2 ≤ (c (n + 1) : ℝ) := by exact_mod_cast hge2
      nlinarith
    have hbert : (c (n + 1) : ℝ) < 2 * (c n : ℝ) := by exact_mod_cast c_succ_lt_two_mul (by omega)
    have hX_lt : (c (n + 1) : ℝ) ^ 2 - 1 < (2 * (c n : ℝ)) ^ 2 := by nlinarith
    have hX_pow : ((c (n + 1) : ℝ) ^ 2 - 1) ^ (0.45 : ℝ) ≤ (2 : ℝ) ^ (0.9 : ℝ) * (c n : ℝ) ^ (0.9 : ℝ) := by
      have h1 : ((c (n + 1) : ℝ) ^ 2 - 1) ^ (0.45 : ℝ) ≤ ((2 * (c n : ℝ)) ^ 2) ^ (0.45 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hX_lt.le (by norm_num)
      have h2 : ((2 * (c n : ℝ)) ^ 2) ^ (0.45 : ℝ) = (2 : ℝ) ^ (0.9 : ℝ) * (c n : ℝ) ^ (0.9 : ℝ) := by
        rw [← Real.rpow_natCast (2 * (c n : ℝ)) 2, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by norm_num) hcn_pos.le]
        norm_num
      linarith
    have hpow_le_cn : (2 : ℝ) ^ (0.9 : ℝ) * (c n : ℝ) ^ (0.9 : ℝ) ≤ (c n : ℝ) := by
      have hsplit : (c n : ℝ) ^ (0.9 : ℝ) = (c n : ℝ) * (c n : ℝ) ^ (-0.1 : ℝ) := by
        rw [← Real.rpow_one_add' hcn_pos.le (by norm_num)]; norm_num
      rw [hsplit]
      nlinarith
    have hleft : ((c n ^ 2 : ℕ) : ℝ) ≤ ((c (n + 1) : ℝ) ^ 2 - 1) - ((c (n + 1) : ℝ) ^ 2 - 1) ^ (0.45 : ℝ) := by
      push_cast
      linarith
    have hright : (c (n + 1) : ℝ) ^ 2 - 1 < ((c (n + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; linarith
    have hle_ioo := cyclicCount_le_Ioo hleft hright
    have hk_le : k ≤ CyclicCountInIoc ((c (n + 1) : ℝ) ^ 2 - 1) (((c (n + 1) : ℝ) ^ 2 - 1) ^ (0.45 : ℝ)) := by
      have : (k : ℝ) ≤ (CyclicCountInIoc ((c (n + 1) : ℝ) ^ 2 - 1)
          (((c (n + 1) : ℝ) ^ 2 - 1) ^ (0.45 : ℝ)) : ℝ) := le_trans hXk hXc
      exact_mod_cast this
    exact le_trans hk_le hle_ioo
  rw [eventually_atTop] at hev
  rcases hev with ⟨NB, hNB⟩
  exact ⟨max NB 1, le_max_right NB 1, fun n hn => hNB n (le_trans (le_max_left NB 1) hn)⟩

/-- **Corollary 4(5) & Remark 5**: For every `k`, both Oppermann half-intervals `(n^2 - n, n^2)`
and `(n^2, n^2 + n)` contain at least `k` cyclic numbers for all sufficiently large `n`
(resolving asymptotically Conjectures 6, 7, 19 existence, and the cyclic-cyclic Conjecture 20),
and Conjectures 23, 25, 44, and 50 all hold for all sufficiently large `n`. -/
theorem cor4_5_asymptotic
    (hCount : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ᶠ x : ℝ in atTop,
      κ₀ * x ^ (0.45 : ℝ) / Real.log x ≤ (CyclicCountInIoc x (x ^ (0.45 : ℝ)) : ℝ)) :
    (∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      k ≤ ((Finset.Ioo (n ^ 2 - n) (n ^ 2)).filter IsCyclicNum).card ∧
      k ≤ ((Finset.Ioo (n ^ 2) (n ^ 2 + n)).filter IsCyclicNum).card ∧
      k ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter IsCyclicNum).card) ∧
    (∀ᶠ n : ℕ in atTop, 6 ≤ ((Finset.Ioo (c n ^ 2) (c (n + 1) ^ 2)).filter IsCyclicNum).card) ∧
    (∀ᶠ n : ℕ in atTop, (c (n + 1) : ℝ) ≤ (c n : ℝ) + Real.sqrt (c n)) ∧
    (∀ᶠ n : ℕ in atTop, Real.sqrt (c (n + 1)) - Real.sqrt (c n) < 1) ∧
    (∀ᶠ n : ℕ in atTop, (c (n + 1) : ℝ) - (c n : ℝ) < (22 : ℝ) / 25 * Real.sqrt (c n) * Real.log (c n)) := by
  have hGap := theorem2_gap_bound hCount
  rcases hCount with ⟨κ₀, hκ₀, hCount_ev⟩
  have hcnt_tendsto : Tendsto (fun x : ℝ => κ₀ * x ^ (0.45 : ℝ) / Real.log x) atTop atTop := by
    have h := (tendsto_rpow_div_log_atTop (by norm_num : (0 : ℝ) < 0.45)).const_mul_atTop hκ₀
    simpa [mul_div_assoc] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Oppermann / Legendre / Desboves / k-fold Oppermann (cyclic-cyclic)
    intro k
    have hX1_t : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 - 1)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hX2_t : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 + (n : ℝ) - 1)) atTop atTop := by
      refine tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 1] with n hn; linarith) hX1_t
    have hsmall : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (0.9 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-0.1 : ℝ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.1)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      have hmul := hr.mul hrat
      simp only [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcomb : ((n : ℝ) + 1) ^ (-0.1 : ℝ) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (0.9 : ℝ) := by
        rw [mul_comm, ← Real.rpow_one_add' hp.le (by norm_num)]; norm_num
      rw [mul_div_assoc', hcomb]
    filter_upwards [hX1_t.eventually hCount_ev, hX1_t.eventually (hcnt_tendsto.eventually_ge_atTop (k : ℝ)),
                    hX1_t.eventually (eventually_ge_atTop (1 : ℝ)),
                    hX2_t.eventually hCount_ev, hX2_t.eventually (hcnt_tendsto.eventually_ge_atTop (k : ℝ)),
                    hX2_t.eventually (eventually_ge_atTop (1 : ℝ)),
                    (tendsto_order.mp hsmall).2 (1 / 2 : ℝ) (by norm_num),
                    eventually_ge_atTop 4] with
      n h1c h1k h1ge h2c h2k h2ge hsm hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow_le : ((n : ℝ) + 1) ^ (0.9 : ℝ) < (n : ℝ) / 2 := by
      rw [div_lt_iff₀ hn_pos] at hsm; linarith
    have h1pow : ((n : ℝ) ^ 2 - 1) ^ (0.45 : ℝ) ≤ ((n : ℝ) + 1) ^ (0.9 : ℝ) := by
      have hle : (n : ℝ) ^ 2 - 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      calc ((n : ℝ) ^ 2 - 1) ^ (0.45 : ℝ)
          ≤ (((n : ℝ) + 1) ^ 2) ^ (0.45 : ℝ) := Real.rpow_le_rpow (by linarith) hle (by norm_num)
        _ = ((n : ℝ) + 1) ^ (0.9 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]; norm_num
    have h2pow : ((n : ℝ) ^ 2 + (n : ℝ) - 1) ^ (0.45 : ℝ) ≤ ((n : ℝ) + 1) ^ (0.9 : ℝ) := by
      have hle : (n : ℝ) ^ 2 + (n : ℝ) - 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      calc ((n : ℝ) ^ 2 + (n : ℝ) - 1) ^ (0.45 : ℝ)
          ≤ (((n : ℝ) + 1) ^ 2) ^ (0.45 : ℝ) := Real.rpow_le_rpow (by linarith) hle (by norm_num)
        _ = ((n : ℝ) + 1) ^ (0.9 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hleft1 : ((n ^ 2 - n : ℕ) : ℝ) ≤ ((n : ℝ) ^ 2 - 1) - ((n : ℝ) ^ 2 - 1) ^ (0.45 : ℝ) := by
      rw [Nat.cast_sub (by nlinarith : n ≤ n ^ 2)]
      push_cast
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hright1 : (n : ℝ) ^ 2 - 1 < ((n ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    have hleft2 : ((n ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) ^ 2 + (n : ℝ) - 1) - ((n : ℝ) ^ 2 + (n : ℝ) - 1) ^ (0.45 : ℝ) := by
      push_cast
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hright2 : (n : ℝ) ^ 2 + (n : ℝ) - 1 < ((n ^ 2 + n : ℕ) : ℝ) := by push_cast; linarith
    have hk1 : k ≤ ((Finset.Ioo (n ^ 2 - n) (n ^ 2)).filter IsCyclicNum).card := by
      refine le_trans ?_ (cyclicCount_le_Ioo hleft1 hright1)
      have : (k : ℝ) ≤ (CyclicCountInIoc ((n : ℝ) ^ 2 - 1) (((n : ℝ) ^ 2 - 1) ^ (0.45 : ℝ)) : ℝ) :=
        le_trans h1k h1c
      exact_mod_cast this
    have hk2 : k ≤ ((Finset.Ioo (n ^ 2) (n ^ 2 + n)).filter IsCyclicNum).card := by
      refine le_trans ?_ (cyclicCount_le_Ioo hleft2 hright2)
      have : (k : ℝ) ≤ (CyclicCountInIoc ((n : ℝ) ^ 2 + (n : ℝ) - 1)
          (((n : ℝ) ^ 2 + (n : ℝ) - 1) ^ (0.45 : ℝ)) : ℝ) := le_trans h2k h2c
      exact_mod_cast this
    have hk3 : k ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter IsCyclicNum).card := by
      refine le_trans hk2 (Finset.card_le_card ?_)
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hI, hcyc⟩
      rcases Finset.mem_Ioo.mp hI with ⟨hgt, hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hgt, by nlinarith⟩, hcyc⟩
    exact ⟨hk1, hk2, hk3⟩
  · -- Conjecture 23 (Brocard): k = 6 in Corollary 4(4)
    obtain ⟨NB, _, hNB⟩ := cor4_4_conj24 ⟨κ₀, hκ₀, hCount_ev⟩ 6
    filter_upwards [eventually_ge_atTop NB] with n hn using hNB n hn
  · -- Conjecture 25 (Schinzel P_1): k = 0 in Corollary 4(3)
    obtain ⟨N, hN⟩ := cor4_3_conj49 hGap 0
    filter_upwards [eventually_gt_atTop N] with n hn
    have h1 := hN n hn
    simp only [Int.cast_zero, add_zero] at h1
    linarith
  · -- Conjecture 44 (Andrica): ε = 1 in Corollary 4(2)
    obtain ⟨N, hN⟩ := cor4_2_conj47 hGap (ε := 1) (by norm_num)
    filter_upwards [eventually_gt_atTop N] with n hn using hN n hn
  · -- Conjecture 50 (Carneiro)
    obtain ⟨N, hN⟩ := cor4_3_conj49 hGap 0
    have hlog : ∀ᶠ n : ℕ in atTop, (25 : ℝ) / 22 ≤ Real.log (c n) :=
      (Real.tendsto_log_atTop.comp tendsto_c_atTop).eventually_ge_atTop ((25 : ℝ) / 22)
    filter_upwards [eventually_gt_atTop N, hlog, eventually_ge_atTop 1] with n hn hln hn1
    have h1 := hN n hn
    simp only [Int.cast_zero, add_zero] at h1
    have hsp : (0 : ℝ) < Real.sqrt (c n) := Real.sqrt_pos.mpr (by exact_mod_cast c_pos hn1)
    nlinarith

end CyclicNumbers
