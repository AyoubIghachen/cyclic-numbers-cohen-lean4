import LeanProofs.Szele
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 1: Counting non-squarefree and non-cyclic `P_2` numbers in short intervals

This file gives a 100% self-contained, axiom-free (0 `sorry`, 0 external hypotheses)
Lean 4 proof of Lemma 1 of the paper:
for all reals `x ≥ 10`, `1 ≤ H ≤ x / 2`, and `z ≥ 2`,
  `N2Star x H z ≤ 4 * H / z + 4 * x^(1/3) + 4 * H * x^(-1/3)`.
-/

namespace CyclicNumbers

open Real
open scoped Classical

/-- The finite set of integers `m ∈ (x - H, x]` with `P^-(m) ≥ z` that are either
(a) non-squarefree, or (b) squarefree, non-cyclic, and `Ω(m) = 2`. -/
noncomputable def N2StarSet (x H z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun (m : ℕ) =>
    x - H < (m : ℝ) ∧ (m : ℝ) ≤ x ∧ z ≤ (m.minFac : ℝ) ∧
      (¬Squarefree m ∨ (Squarefree m ∧ ¬IsCyclicNum m ∧ m.primeFactorsList.length = 2))

/-- Cardinality `N_2^*(x - H, H; z)` from Lemma 1. -/
noncomputable def N2Star (x H z : ℝ) : ℕ :=
  (N2StarSet x H z).card

/-! ### Elementary counting and summation helpers (pure algebra, zero calculus) -/

/-- Any finite set of naturals lying inside `(a, b]` (with `a ≤ b`) has cardinality `≤ (b - a) + 1`. -/
lemma card_nat_in_Ioc_le {a b : ℝ} (hab : a ≤ b) {S : Finset ℕ}
    (hS : ∀ k ∈ S, a < (k : ℝ) ∧ (k : ℝ) ≤ b) :
    (S.card : ℝ) ≤ (b - a) + 1 := by
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo_mem : lo ∈ S := Finset.min'_mem S hne
    have hhi_mem : hi ∈ S := Finset.max'_mem S hne
    have hlo_le_hi : lo ≤ hi := Finset.min'_le S hi hhi_mem
    have hsub : S ⊆ Finset.Icc lo hi := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hcard : S.card ≤ hi + 1 - lo := by
      have h1 := Finset.card_le_card hsub
      simpa [Nat.card_Icc] using h1
    have hcardR : (S.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
      have h2 : (S.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hlo_gt : a < (lo : ℝ) := (hS lo hlo_mem).1
    have hhi_le : (hi : ℝ) ≤ b := (hS hi hhi_mem).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith

/-- Any finite set of naturals `q ∈ (a, b]` with `q ≥ 1` and `p ∣ (q - 1)` has
cardinality `≤ (b - a) / p + 1`. -/
lemma card_nat_congr_one_le {a b : ℝ} (hab : a ≤ b) {p : ℕ} (hp : 0 < p) {S : Finset ℕ}
    (hS : ∀ q ∈ S, a < (q : ℝ) ∧ (q : ℝ) ≤ b ∧ 1 ≤ q ∧ p ∣ (q - 1)) :
    (S.card : ℝ) ≤ (b - a) / (p : ℝ) + 1 := by
  let f : ℕ → ℕ := fun q => (q - 1) / p
  have hinj : Set.InjOn f S := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    have hd₁ := (hS q₁ hq₁).2.2.2
    have h1₁ := (hS q₁ hq₁).2.2.1
    have hd₂ := (hS q₂ hq₂).2.2.2
    have h1₂ := (hS q₂ hq₂).2.2.1
    have he₁ : q₁ - 1 = f q₁ * p := (Nat.div_mul_cancel hd₁).symm
    have he₂ : q₂ - 1 = f q₂ * p := (Nat.div_mul_cancel hd₂).symm
    rw [hfeq] at he₁
    omega
  have hcard_eq : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard_eq]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hab' : (a - 1) / (p : ℝ) ≤ (b - 1) / (p : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) hpR.le
  have himg : ∀ k ∈ S.image f, (a - 1) / (p : ℝ) < (k : ℝ) ∧ (k : ℝ) ≤ (b - 1) / (p : ℝ) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    have hq_info := hS q hq
    have hq_eq : ((q - 1 : ℕ) : ℝ) = (f q : ℝ) * (p : ℝ) := by
      have hnat : q - 1 = f q * p := (Nat.div_mul_cancel hq_info.2.2.2).symm
      exact_mod_cast hnat
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub hq_info.2.2.1
    rw [hq_sub] at hq_eq
    have hfq : (f q : ℝ) = ((q : ℝ) - 1) / (p : ℝ) := by
      field_simp [hpR.ne']
      linarith
    rw [hfq]
    constructor
    · exact div_lt_div_of_pos_right (by linarith [hq_info.1]) hpR
    · exact div_le_div_of_nonneg_right (by linarith [hq_info.2.1]) hpR.le
  have hres := card_nat_in_Ioc_le hab' himg
  have hdiff : (b - 1) / (p : ℝ) - (a - 1) / (p : ℝ) = (b - a) / (p : ℝ) := by ring
  linarith

/-- Telescoping bound `∑_{n=k}^N 1/n^2 ≤ 1/k^2 + 1/k`. -/
lemma sum_inv_sq_Icc_le {k N : ℕ} (hk : 2 ≤ k) :
    ∑ n ∈ Finset.Icc k N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) := by
  by_cases hle : N < k
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hle' : k ≤ N := Nat.not_lt.mp hle
    have hsplit : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not : k ∉ Finset.Icc (k + 1) N := by simp
    rw [hsplit, Finset.sum_insert hk_not]
    have htail : ∑ n ∈ Finset.Icc (k + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
      have hstep : ∀ n ∈ Finset.Icc (k + 1) N,
          (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
        intro n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (show 2 ≤ n by omega)
        have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
        have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hn1.ne' hn0.ne']
        have hnum : 1 * (n : ℝ) - (n - 1) * 1 = 1 := by ring
        rw [hnum]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hstrong : ∀ M, k ≤ M →
          ∑ n ∈ Finset.Icc (k + 1) M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (k : ℝ) - 1 / (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        | succ r hr ihr =>
          have hi2 : Finset.Icc (k + 1) (r + 1) = insert (r + 1) (Finset.Icc (k + 1) r) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn2 : r + 1 ∉ Finset.Icc (k + 1) r := by simp
          rw [hi2, Finset.sum_insert hn2, ihr]
          push_cast
          ring
      calc ∑ n ∈ Finset.Icc (k + 1) N, (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Icc (k + 1) N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = 1 / (k : ℝ) - 1 / (N : ℝ) := hstrong N hle'
        _ ≤ 1 / (k : ℝ) := by
            have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
            linarith
    linarith

lemma sum_inv_sq_le_two_div_z {z : ℝ} (hz : 2 ≤ z) {N : ℕ} :
    ∑ n ∈ Finset.Icc ⌈z⌉₊ N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / z := by
  have hk2 : 2 ≤ ⌈z⌉₊ := by
    have h1 : (2 : ℝ) ≤ (⌈z⌉₊ : ℝ) := le_trans hz (Nat.le_ceil z)
    exact_mod_cast h1
  have h1 := sum_inv_sq_Icc_le (N := N) hk2
  have hz_le : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
  have hzpos : (0 : ℝ) < z := by linarith
  have hkpos : (0 : ℝ) < (⌈z⌉₊ : ℝ) := by linarith
  have hinv1 : 1 / (⌈z⌉₊ : ℝ) ≤ 1 / z := one_div_le_one_div_of_le hzpos hz_le
  have hinv2 : 1 / (⌈z⌉₊ : ℝ) ^ 2 ≤ 1 / z := by
    calc 1 / (⌈z⌉₊ : ℝ) ^ 2 ≤ 1 / z ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ ≤ 1 / z := one_div_le_one_div_of_le hzpos (by nlinarith)
  have htwo : 1 / z + 1 / z = 2 / z := by ring
  linarith

/-- Telescoping bound `∑_{t=1}^T 1 / √t ≤ 2 √T`. -/
lemma sum_inv_sqrt_Icc_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t ≤ 2 * Real.sqrt T := by
  induction T with
  | zero =>
    simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hins, Finset.sum_insert hnot]
    have hsm : (0 : ℝ) ≤ Real.sqrt m := Real.sqrt_nonneg m
    have hsm1 : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt m ≤ Real.sqrt (m + 1 : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hdiff : (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) * (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) = 1 := by
      have hsq1 : Real.sqrt (m + 1 : ℕ) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq0 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hstep : 1 / Real.sqrt (m + 1 : ℕ) ≤ 2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) := by
      rw [div_le_iff₀ hsm1]
      nlinarith
    linarith

/-! ### Cube-root arithmetic helpers -/

lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma rpow_one_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma rpow_one_third_mul_neg {x : ℝ} (hx : 0 < x) :
    x ^ ((1 : ℝ) / 6) / Real.sqrt x = x ^ (-(1 : ℝ) / 3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
  norm_num

lemma sqrt_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ ((1 : ℝ) / 3)) = x ^ ((1 : ℝ) / 6) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-! ### Case 1: Non-squarefree integers in `(x - H, x]` with `P^-(m) ≥ z` -/

noncomputable def NonSquarefreeSet (x H z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun (m : ℕ) =>
    x - H < (m : ℝ) ∧ (m : ℝ) ≤ x ∧ z ≤ (m.minFac : ℝ) ∧ ¬Squarefree m

noncomputable def SqfNonCyclicP2Set (x H z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun (m : ℕ) =>
    x - H < (m : ℝ) ∧ (m : ℝ) ≤ x ∧ z ≤ (m.minFac : ℝ) ∧
      Squarefree m ∧ ¬IsCyclicNum m ∧ m.primeFactorsList.length = 2

lemma card_nonSquarefree_le {x H z : ℝ} (hx : 10 ≤ x) (hH1 : 1 ≤ H) (hHx : H ≤ x / 2)
    (hz : 2 ≤ z) :
    ((NonSquarefreeSet x H z).card : ℝ)
      ≤ 2 * H / z + 2 * x ^ ((1 : ℝ) / 3) + 2 * H * x ^ (-(1 : ℝ) / 3) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx13_pos : (0 : ℝ) < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hxpos _
  let S : Finset ℕ := NonSquarefreeSet x H z
  let T : ℕ := ⌊x ^ ((1 : ℝ) / 3)⌋₊
  let Fiber (k : ℕ) : Finset ℕ :=
    S.filter fun m => ∃ p : ℕ, x ^ ((1 : ℝ) / 3) < (p : ℝ) ∧ m = k * p ^ 2
  let S1a := S.filter fun m => ∃ p ∈ Finset.Icc ⌈z⌉₊ T, p ^ 2 ∣ m
  let S1b := (Finset.Icc 1 T).biUnion Fiber
  have hcover : S ⊆ S1a ∪ S1b := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm)
    have hpos : 1 ≤ m := (Finset.mem_Icc.mp hm'.1).1
    have hmx : (m : ℝ) ≤ x := hm'.2.2.1
    have hminf : z ≤ (m.minFac : ℝ) := hm'.2.2.2.1
    have hnsq : ¬Squarefree m := hm'.2.2.2.2
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p, hp, hpp⟩ := hnsq
    have hp_sq : p ^ 2 ∣ m := by simpa [sq] using hpp
    have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by norm_num)) hp_sq
    have hmin_le : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
    have hzp : z ≤ (p : ℝ) := le_trans hminf (by exact_mod_cast hmin_le)
    have hceil_le : ⌈z⌉₊ ≤ p := Nat.ceil_le.mpr hzp
    by_cases hpT : p ≤ T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, ⟨p, Finset.mem_Icc.mpr ⟨hceil_le, hpT⟩, hp_sq⟩⟩)
    · have hpT' : T < p := Nat.not_le.mp hpT
      have hpgt : x ^ ((1 : ℝ) / 3) < (p : ℝ) := by
        have hfl := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 3))
        have hle1 : (T + 1 : ℕ) ≤ p := hpT'
        have hleR : ((T : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hle1
        linarith
      rcases hp_sq with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp at hk
        omega
      have hk_le_T : k ≤ T := by
        apply Nat.le_floor
        have hp2 : x ^ ((2 : ℝ) / 3) < (p : ℝ) ^ 2 := by
          rw [← rpow_one_third_sq hxpos.le]
          exact pow_lt_pow_left₀ hpgt hx13_pos.le (by norm_num)
        have hkp2 : (k : ℝ) * (p : ℝ) ^ 2 ≤ x := by
          have : (m : ℝ) = (k : ℝ) * (p : ℝ) ^ 2 := by
            rw [mul_comm] at hk
            exact_mod_cast hk
          linarith
        have hkx : (k : ℝ) * x ^ ((2 : ℝ) / 3) < x := by
          calc (k : ℝ) * x ^ ((2 : ℝ) / 3)
              < (k : ℝ) * (p : ℝ) ^ 2 := mul_lt_mul_of_pos_left hp2 (by exact_mod_cast hkpos)
            _ ≤ x := hkp2
        have hprod : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 3)]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hkpos, hk_le_T⟩,
         Finset.mem_filter.mpr ⟨hm, p, hpgt, by rw [mul_comm]; exact hk⟩⟩)
  -- Bound S1a
  have hS1a : (S1a.card : ℝ) ≤ 2 * H / z + x ^ ((1 : ℝ) / 3) := by
    have hbi : S1a ⊆ (Finset.Icc ⌈z⌉₊ T).biUnion (fun p => S.filter (fun m => p ^ 2 ∣ m)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, p, hp, hpd⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hmS, hpd⟩⟩
    have hcard_le : (S1a.card : ℝ) ≤ ∑ p ∈ Finset.Icc ⌈z⌉₊ T,
        ((S.filter (fun m => p ^ 2 ∣ m)).card : ℝ) := by
      have h1 := le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
      exact_mod_cast h1
    have hterm : ∀ p ∈ Finset.Icc ⌈z⌉₊ T,
        ((S.filter (fun m => p ^ 2 ∣ m)).card : ℝ) ≤ H / (p : ℝ) ^ 2 + 1 := by
      intro p hp
      have hp2 : 2 ≤ p := by
        have h1 : (2 : ℝ) ≤ (⌈z⌉₊ : ℝ) := le_trans hz (Nat.le_ceil z)
        have h2 : ⌈z⌉₊ ≤ p := (Finset.mem_Icc.mp hp).1
        have h1' : 2 ≤ ⌈z⌉₊ := by exact_mod_cast h1
        omega
      let Sp := S.filter (fun m => p ^ 2 ∣ m)
      let f : ℕ → ℕ := fun m => m / p ^ 2
      have hinj : Set.InjOn f Sp := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hd₁ := (Finset.mem_filter.mp hm₁).2
        have hd₂ := (Finset.mem_filter.mp hm₂).2
        have h1 := Nat.div_mul_cancel hd₁
        have h2 := Nat.div_mul_cancel hd₂
        dsimp only [f] at heq
        have : m₁ / p ^ 2 * p ^ 2 = m₂ / p ^ 2 * p ^ 2 := by rw [heq]
        omega
      have hceq : Sp.card = (Sp.image f).card := (Finset.card_image_of_injOn hinj).symm
      rw [hceq]
      have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have hab : (x - H) / (p : ℝ) ^ 2 ≤ x / (p : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hp2pos.le
      have himg : ∀ k ∈ Sp.image f,
          (x - H) / (p : ℝ) ^ 2 < (k : ℝ) ∧ (k : ℝ) ≤ x / (p : ℝ) ^ 2 := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_filter.mp hm
        have hmS := Finset.mem_filter.mp hm'.1
        have hm_eq : (m : ℝ) = (f m : ℝ) * (p : ℝ) ^ 2 := by
          have hnat : f m * p ^ 2 = m := Nat.div_mul_cancel hm'.2
          exact_mod_cast hnat.symm
        have hfm : (f m : ℝ) = (m : ℝ) / (p : ℝ) ^ 2 := by
          field_simp [hp2pos.ne']
          linarith
        rw [hfm]
        exact ⟨div_lt_div_of_pos_right hmS.2.1 hp2pos,
               div_le_div_of_nonneg_right hmS.2.2.1 hp2pos.le⟩
      have hres := card_nat_in_Ioc_le hab himg
      have hdiff : x / (p : ℝ) ^ 2 - (x - H) / (p : ℝ) ^ 2 = H / (p : ℝ) ^ 2 := by ring
      linarith
    calc (S1a.card : ℝ)
        ≤ ∑ p ∈ Finset.Icc ⌈z⌉₊ T, (H / (p : ℝ) ^ 2 + 1) :=
          le_trans hcard_le (Finset.sum_le_sum hterm)
      _ = H * (∑ p ∈ Finset.Icc ⌈z⌉₊ T, (1 : ℝ) / (p : ℝ) ^ 2) + ((Finset.Icc ⌈z⌉₊ T).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ H * (2 / z) + (T : ℝ) := by
          have hs1 := sum_inv_sq_le_two_div_z (N := T) hz
          have hs2 : ((Finset.Icc ⌈z⌉₊ T).card : ℝ) ≤ (T : ℝ) := by
            have hle : (Finset.Icc ⌈z⌉₊ T).card ≤ T := by
              rw [Nat.card_Icc]
              have hz2 : 2 ≤ ⌈z⌉₊ := by
                have : (2 : ℝ) ≤ (⌈z⌉₊ : ℝ) := le_trans hz (Nat.le_ceil z)
                exact_mod_cast this
              omega
            exact_mod_cast hle
          nlinarith
      _ ≤ 2 * H / z + x ^ ((1 : ℝ) / 3) := by
          have hT : (T : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le hx13_pos.le
          have : H * (2 / z) = 2 * H / z := by ring
          linarith
  -- Bound S1b
  have hS1b : (S1b.card : ℝ) ≤ x ^ ((1 : ℝ) / 3) + 2 * H * x ^ (-(1 : ℝ) / 3) := by
    have hcard_le : (S1b.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 T, ((Fiber k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ k ∈ Finset.Icc 1 T,
        ((Fiber k).card : ℝ) ≤ 1 + H / Real.sqrt (2 * (k : ℝ) * x) := by
      intro k hk
      have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      let f : ℕ → ℕ := fun m => Nat.sqrt (m / k)
      have hinj : Set.InjOn f (Fiber k) := by
        intro m₁ hm₁ m₂ hm₂ heq
        rcases (Finset.mem_filter.mp hm₁).2 with ⟨p₁, _, rfl⟩
        rcases (Finset.mem_filter.mp hm₂).2 with ⟨p₂, _, rfl⟩
        have h1 : f (k * p₁ ^ 2) = p₁ := by
          simp only [f, Nat.mul_div_right _ hkpos, sq, Nat.sqrt_eq]
        have h2 : f (k * p₂ ^ 2) = p₂ := by
          simp only [f, Nat.mul_div_right _ hkpos, sq, Nat.sqrt_eq]
        rw [h1, h2] at heq
        rw [heq]
      have hceq : (Fiber k).card = ((Fiber k).image f).card := (Finset.card_image_of_injOn hinj).symm
      rw [hceq]
      have hxH_pos : (0 : ℝ) < x - H := by linarith
      have hab : Real.sqrt ((x - H) / (k : ℝ)) ≤ Real.sqrt (x / (k : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hkR.le)
      have himg : ∀ p ∈ (Fiber k).image f,
          Real.sqrt ((x - H) / (k : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (x / (k : ℝ)) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_filter.mp hm
        have hmS := Finset.mem_filter.mp hm'.1
        rcases hm'.2 with ⟨q, _, rfl⟩
        have hfq : f (k * q ^ 2) = q := by
          simp only [f, Nat.mul_div_right _ hkpos, sq, Nat.sqrt_eq]
        rw [hfq]
        have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hmq : ((k * q ^ 2 : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) ^ 2 := by push_cast; ring
        rw [hmq] at hmS
        constructor
        · rw [Real.sqrt_lt' (by
            have : (0 : ℝ) < (k : ℝ) * (q : ℝ) ^ 2 := by linarith [hmS.2.1]
            nlinarith)]
          rw [div_lt_iff₀ hkR]
          linarith [hmS.2.1]
        · rw [Real.le_sqrt hq_nonneg (by positivity), le_div_iff₀ hkR]
          linarith [hmS.2.2.1]
      have hres := card_nat_in_Ioc_le hab himg
      have hlen : Real.sqrt (x / (k : ℝ)) - Real.sqrt ((x - H) / (k : ℝ)) ≤
          H / Real.sqrt (2 * (k : ℝ) * x) := by
        have hsqa : Real.sqrt (x / (k : ℝ)) ^ 2 = x / (k : ℝ) := Real.sq_sqrt (by positivity)
        have hsqb : Real.sqrt ((x - H) / (k : ℝ)) ^ 2 = (x - H) / (k : ℝ) := Real.sq_sqrt (by positivity)
        have hsum_pos : (0 : ℝ) < Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ)) := by
          have h1 : (0 : ℝ) < Real.sqrt (x / (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
          have h2 : (0 : ℝ) ≤ Real.sqrt ((x - H) / (k : ℝ)) := Real.sqrt_nonneg _
          linarith
        have hmul : (Real.sqrt (x / (k : ℝ)) - Real.sqrt ((x - H) / (k : ℝ))) *
            (Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ))) = H / (k : ℝ) := by
          calc (Real.sqrt (x / (k : ℝ)) - Real.sqrt ((x - H) / (k : ℝ))) *
              (Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ)))
              = Real.sqrt (x / (k : ℝ)) ^ 2 - Real.sqrt ((x - H) / (k : ℝ)) ^ 2 := by ring
            _ = x / (k : ℝ) - (x - H) / (k : ℝ) := by rw [hsqa, hsqb]
            _ = H / (k : ℝ) := by ring
        have hdiv : Real.sqrt (x / (k : ℝ)) - Real.sqrt ((x - H) / (k : ℝ)) =
            (H / (k : ℝ)) / (Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ))) := by
          rw [eq_div_iff hsum_pos.ne']
          exact hmul
        rw [hdiv]
        have hlow : 2 * Real.sqrt ((x - H) / (k : ℝ)) ≤
            Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ)) := by linarith
        have hlow2 : Real.sqrt (2 * x / (k : ℝ)) ≤ 2 * Real.sqrt ((x - H) / (k : ℝ)) := by
          have h4 : 2 * x / (k : ℝ) ≤ 4 * ((x - H) / (k : ℝ)) := by
            have hrew : 4 * ((x - H) / (k : ℝ)) = (4 * (x - H)) / (k : ℝ) := by ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith) hkR.le
          calc Real.sqrt (2 * x / (k : ℝ))
              ≤ Real.sqrt (4 * ((x - H) / (k : ℝ))) := Real.sqrt_le_sqrt h4
            _ = Real.sqrt 4 * Real.sqrt ((x - H) / (k : ℝ)) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt ((x - H) / (k : ℝ)) := by
                have : Real.sqrt 4 = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [this]
        have hdenom : Real.sqrt (2 * x / (k : ℝ)) ≤
            Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ)) := le_trans hlow2 hlow
        have hpos_d : (0 : ℝ) < Real.sqrt (2 * x / (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        calc (H / (k : ℝ)) / (Real.sqrt (x / (k : ℝ)) + Real.sqrt ((x - H) / (k : ℝ)))
            ≤ (H / (k : ℝ)) / Real.sqrt (2 * x / (k : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hpos_d hdenom
          _ = H / Real.sqrt (2 * (k : ℝ) * x) := by
              have h2x_pos : (0 : ℝ) < 2 * x := by linarith
              have hk_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkR.le
              have hsq_eq : Real.sqrt (2 * x / (k : ℝ)) = Real.sqrt (2 * x) / Real.sqrt (k : ℝ) :=
                Real.sqrt_div h2x_pos.le (k : ℝ)
              have hsq_mul : Real.sqrt (2 * (k : ℝ) * x) = Real.sqrt (k : ℝ) * Real.sqrt (2 * x) := by
                rw [show 2 * (k : ℝ) * x = (k : ℝ) * (2 * x) by ring, Real.sqrt_mul hkR.le]
              rw [hsq_eq, hsq_mul]
              field_simp [hkR.ne', (Real.sqrt_pos.mpr hkR).ne', (Real.sqrt_pos.mpr h2x_pos).ne']
              nlinarith [hk_sq]
      linarith
    calc (S1b.card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 T, (1 + H / Real.sqrt (2 * (k : ℝ) * x)) :=
          le_trans hcard_le (Finset.sum_le_sum hterm)
      _ = (T : ℝ) + (H / Real.sqrt (2 * x)) * ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro k _
          rw [show 2 * (k : ℝ) * x = (2 * x) * (k : ℝ) by ring,
              Real.sqrt_mul (by linarith)]
          ring
      _ ≤ (T : ℝ) + (H / Real.sqrt (2 * x)) * (2 * Real.sqrt T) := by
          gcongr
          exact sum_inv_sqrt_Icc_le T
      _ ≤ x ^ ((1 : ℝ) / 3) + 2 * H * x ^ (-(1 : ℝ) / 3) := by
          have hT : (T : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le hx13_pos.le
          have hsqrtT : Real.sqrt T ≤ x ^ ((1 : ℝ) / 6) := by
            calc Real.sqrt T ≤ Real.sqrt (x ^ ((1 : ℝ) / 3)) := Real.sqrt_le_sqrt hT
              _ = x ^ ((1 : ℝ) / 6) := sqrt_rpow_one_third hxpos.le
          have h2x : Real.sqrt x ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith)
          have hfrac : H / Real.sqrt (2 * x) * (2 * Real.sqrt T) ≤ 2 * H * x ^ (-(1 : ℝ) / 3) := by
            calc H / Real.sqrt (2 * x) * (2 * Real.sqrt T)
                ≤ H / Real.sqrt x * (2 * x ^ ((1 : ℝ) / 6)) := by
                  have h1 : H / Real.sqrt (2 * x) ≤ H / Real.sqrt x :=
                    div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hxpos) h2x
                  have h2 : 2 * Real.sqrt T ≤ 2 * x ^ ((1 : ℝ) / 6) := by linarith
                  exact mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = 2 * H * (x ^ ((1 : ℝ) / 6) / Real.sqrt x) := by ring
              _ = 2 * H * x ^ (-(1 : ℝ) / 3) := by rw [rpow_one_third_mul_neg hxpos]
          linarith
  have hunion : (S.card : ℝ) ≤ (S1a.card : ℝ) + (S1b.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hcover) (Finset.card_union_le S1a S1b)
    exact_mod_cast h1
  linarith

/-! ### Case 2: Squarefree non-cyclic `P_2` numbers in `(x - H, x]` with `P^-(m) ≥ z` -/

lemma sqf_noncyclic_P2_factor {m : ℕ} (hpos : 0 < m) (hsq : Squarefree m)
    (hnc : ¬IsCyclicNum m) (hom : m.primeFactorsList.length = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧ p ∣ (q - 1) ∧ m.minFac = p := by
  have hbuild : ∀ a b : ℕ, a.Prime → b.Prime → a < b → m = a * b →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧ p ∣ (q - 1) ∧ m.minFac = p := by
    intro p q hp hq hlt hmpq
    have hmin : m.minFac = p := by
      have hm_ne1 : m ≠ 1 := by
        have := hp.two_le; have := hq.two_le; nlinarith
      have hmf_p : m.minFac.Prime := Nat.minFac_prime hm_ne1
      have hmf_le : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le ⟨q, hmpq⟩
      have hmf_dvd : m.minFac ∣ p * q := hmpq ▸ Nat.minFac_dvd m
      rcases hmf_p.dvd_mul.mp hmf_dvd with hd1 | hd2
      · exact (Nat.prime_dvd_prime_iff_eq hmf_p hp).mp hd1
      · have heq := (Nat.prime_dvd_prime_iff_eq hmf_p hq).mp hd2
        omega
    have hdvd : p ∣ (q - 1) := by
      by_contra hndvd
      apply hnc
      rw [isCyclicNum_iff_squarefree_and_no_dvd]
      refine ⟨hpos, hsq, ?_⟩
      intro r s hr hs hrm hsm hrs
      have hr_cases : r = p ∨ r = q := by
        rw [hmpq] at hrm
        rcases hr.dvd_mul.mp hrm with hd1 | hd2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd1)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd2)
      have hs_cases : s = p ∨ s = q := by
        rw [hmpq] at hsm
        rcases hs.dvd_mul.mp hsm with hd1 | hd2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hp).mp hd1)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hq).mp hd2)
      rcases hr_cases with rfl | rfl <;> rcases hs_cases with rfl | rfl
      · exact absurd rfl hrs
      · exact hndvd
      · intro hqp
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp
        omega
      · exact absurd rfl hrs
    exact ⟨p, q, hp, hq, hlt, hmpq, hdvd, hmin⟩
  match hlist : m.primeFactorsList with
  | [p, q] =>
    have hprod : p * q = m := by
      have h1 := Nat.prod_primeFactorsList hpos.ne'
      rw [hlist] at h1
      simpa using h1
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hne : p ≠ q := by
      intro heq
      subst heq
      have hdvd : p * p ∣ m := ⟨1, by linarith⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hbuild p q hp hq hlt hprod.symm
    · exact hbuild q p hq hp hgt (by linarith)
  | [] => simp [hlist] at hom
  | [_] => simp [hlist] at hom
  | _ :: _ :: _ :: _ => simp [hlist] at hom

/-- Elementary quadratic fiber bound (pure algebra, zero calculus) for Subcase 2b. -/
lemma card_nat_quad_fiber_le {x H : ℝ} (hx : 10 ≤ x) (hH1 : 1 ≤ H) (hHx : H ≤ x / 2)
    {t : ℕ} (htpos : 1 ≤ t) {U : Finset ℕ}
    (hU_prop : ∀ u ∈ U, (1 : ℝ) < (u : ℝ) ∧
      x - H < (t : ℝ) * (u : ℝ) ^ 2 + (u : ℝ) ∧ (t : ℝ) * (u : ℝ) ^ 2 + (u : ℝ) ≤ x) :
    (U.card : ℝ) ≤ 1 + H / Real.sqrt ((t : ℝ) * x) := by
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
  by_cases hU : U.card ≤ 1
  · have h1 : (U.card : ℝ) ≤ 1 := by exact_mod_cast hU
    have hpos : (0 : ℝ) ≤ H / Real.sqrt ((t : ℝ) * x) := by positivity
    linarith
  · have hU' : 1 < U.card := Nat.not_le.mp hU
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    let u₁ := U.min' hne
    let u₂ := U.max' hne
    have hu₁_mem : u₁ ∈ U := Finset.min'_mem U hne
    have hu₂_mem : u₂ ∈ U := Finset.max'_mem U hne
    have h12 : u₁ ≤ u₂ := Finset.min'_le U u₂ hu₂_mem
    have hsub : U ⊆ Finset.Icc u₁ u₂ := fun u hu =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le U u hu, Finset.le_max' U u hu⟩
    have hcard_u : U.card - 1 ≤ u₂ - u₁ := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have h1p := hU_prop u₁ hu₁_mem
    have h2p := hU_prop u₂ hu₂_mem
    have hu1_gt1 : (1 : ℝ) < (u₁ : ℝ) := h1p.1
    have hu1_le_u2 : (u₁ : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast h12
    have h2tu1 : (t : ℝ) * (u₁ : ℝ) ^ 2 + (u₁ : ℝ) < 2 * (t : ℝ) * (u₁ : ℝ) ^ 2 := by
      have : (u₁ : ℝ) < (u₁ : ℝ) ^ 2 := by nlinarith
      nlinarith
    have htu1_gt : x / 4 < (t : ℝ) * (u₁ : ℝ) ^ 2 := by linarith [h1p.2.1]
    have hsqrt_lt : Real.sqrt ((t : ℝ) * x) < 2 * (t : ℝ) * (u₁ : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    have hdiff_val :
        ((t : ℝ) * (u₂ : ℝ) ^ 2 + (u₂ : ℝ)) - ((t : ℝ) * (u₁ : ℝ) ^ 2 + (u₁ : ℝ)) =
        ((u₂ : ℝ) - (u₁ : ℝ)) * ((t : ℝ) * ((u₂ : ℝ) + (u₁ : ℝ)) + 1) := by ring
    have hfactor : Real.sqrt ((t : ℝ) * x) < (t : ℝ) * ((u₂ : ℝ) + (u₁ : ℝ)) + 1 := by
      nlinarith
    have hdiff_lt_H :
        ((t : ℝ) * (u₂ : ℝ) ^ 2 + (u₂ : ℝ)) - ((t : ℝ) * (u₁ : ℝ) ^ 2 + (u₁ : ℝ)) < H := by
      linarith [h1p.2.1, h2p.2.2]
    have hu21_pos : (0 : ℝ) < (u₂ : ℝ) - (u₁ : ℝ) := by
      have hge1 : 1 ≤ u₂ - u₁ := by omega
      have h1R : (1 : ℝ) ≤ ((u₂ - u₁ : ℕ) : ℝ) := by exact_mod_cast hge1
      rw [Nat.cast_sub h12] at h1R
      linarith
    have hprod_lt : ((u₂ : ℝ) - (u₁ : ℝ)) * Real.sqrt ((t : ℝ) * x) < H := by
      calc ((u₂ : ℝ) - (u₁ : ℝ)) * Real.sqrt ((t : ℝ) * x)
          < ((u₂ : ℝ) - (u₁ : ℝ)) * ((t : ℝ) * ((u₂ : ℝ) + (u₁ : ℝ)) + 1) :=
            mul_lt_mul_of_pos_left hfactor hu21_pos
        _ < H := by linarith
    have hsqtx_pos : (0 : ℝ) < Real.sqrt ((t : ℝ) * x) := Real.sqrt_pos.mpr (by positivity)
    have hu21_le : (u₂ : ℝ) - (u₁ : ℝ) ≤ H / Real.sqrt ((t : ℝ) * x) := by
      rw [le_div_iff₀ hsqtx_pos]
      linarith
    have hcardR : (U.card : ℝ) - 1 ≤ (u₂ : ℝ) - (u₁ : ℝ) := by
      have h1 : ((U.card - 1 : ℕ) : ℝ) ≤ ((u₂ - u₁ : ℕ) : ℝ) := by exact_mod_cast hcard_u
      rw [Nat.cast_sub (by omega), Nat.cast_sub h12, Nat.cast_one] at h1
      exact h1
    linarith

lemma card_sqf_noncyclic_P2_le {x H z : ℝ} (hx : 10 ≤ x) (hH1 : 1 ≤ H) (hHx : H ≤ x / 2)
    (hz : 2 ≤ z) :
    ((SqfNonCyclicP2Set x H z).card : ℝ)
      ≤ 2 * H / z + 2 * x ^ ((1 : ℝ) / 3) + 2 * H * x ^ (-(1 : ℝ) / 3) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx13_pos : (0 : ℝ) < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hxpos _
  have hx13_gt1 : (1 : ℝ) < x ^ ((1 : ℝ) / 3) := by
    have : (1 : ℝ) ^ ((1 : ℝ) / 3) < x ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
    simpa using this
  let S : Finset ℕ := SqfNonCyclicP2Set x H z
  let T : ℕ := ⌊x ^ ((1 : ℝ) / 3)⌋₊
  let S2a := S.filter fun m => m.minFac ≤ T
  let S2b := S.filter fun m => T < m.minFac
  have hcover : S ⊆ S2a ∪ S2b := by
    intro m hm
    by_cases h : m.minFac ≤ T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, by omega⟩)
  -- Subcase 2a: z ≤ p ≤ x^{1/3}
  have hS2a : (S2a.card : ℝ) ≤ 2 * H / z + x ^ ((1 : ℝ) / 3) := by
    have hbi : S2a ⊆ (Finset.Icc ⌈z⌉₊ T).biUnion (fun p => S.filter (fun m => m.minFac = p)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hleT⟩
      have hzp : z ≤ (m.minFac : ℝ) := (Finset.mem_filter.mp hmS).2.2.2.1
      exact Finset.mem_biUnion.mpr
        ⟨m.minFac, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hzp, hleT⟩,
         Finset.mem_filter.mpr ⟨hmS, rfl⟩⟩
    have hcard_le : (S2a.card : ℝ) ≤ ∑ p ∈ Finset.Icc ⌈z⌉₊ T,
        ((S.filter (fun m => m.minFac = p)).card : ℝ) := by
      have h1 := le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
      exact_mod_cast h1
    have hterm : ∀ p ∈ Finset.Icc ⌈z⌉₊ T,
        ((S.filter (fun m => m.minFac = p)).card : ℝ) ≤ H / (p : ℝ) ^ 2 + 1 := by
      intro p hp
      have hp2 : 2 ≤ p := by
        have h1 : (2 : ℝ) ≤ (⌈z⌉₊ : ℝ) := le_trans hz (Nat.le_ceil z)
        have h2 : ⌈z⌉₊ ≤ p := (Finset.mem_Icc.mp hp).1
        have h1' : 2 ≤ ⌈z⌉₊ := by exact_mod_cast h1
        omega
      let Sp := S.filter (fun m => m.minFac = p)
      let f : ℕ → ℕ := fun m => m / p
      have hinj : Set.InjOn f Sp := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h₁ := Finset.mem_filter.mp hm₁
        have h₂ := Finset.mem_filter.mp hm₂
        have hd₁ : p ∣ m₁ := by rw [← h₁.2]; exact Nat.minFac_dvd m₁
        have hd₂ : p ∣ m₂ := by rw [← h₂.2]; exact Nat.minFac_dvd m₂
        have he1 := Nat.div_mul_cancel hd₁
        have he2 := Nat.div_mul_cancel hd₂
        dsimp only [f] at heq
        have : m₁ / p * p = m₂ / p * p := by rw [heq]
        omega
      have hceq : Sp.card = (Sp.image f).card := (Finset.card_image_of_injOn hinj).symm
      rw [hceq]
      have hppos : (0 : ℝ) < (p : ℝ) := by positivity
      have hab : (x - H) / (p : ℝ) ≤ x / (p : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hppos.le
      have himg : ∀ q ∈ Sp.image f,
          (x - H) / (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ x / (p : ℝ) ∧ 1 ≤ q ∧ p ∣ (q - 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_filter.mp hm
        have hmS := Finset.mem_filter.mp hm'.1
        have hmpos : 0 < m := (Finset.mem_Icc.mp hmS.1).1
        obtain ⟨p', q', hp', hq', hlt, hmpq, hdvd, hminp⟩ :=
          sqf_noncyclic_P2_factor hmpos hmS.2.2.2.2.1 hmS.2.2.2.2.2.1 hmS.2.2.2.2.2.2
        have hpp' : p' = p := hminp.symm.trans hm'.2
        subst hpp'
        have hfm : f m = q' := by
          simp only [f, hmpq, Nat.mul_div_right _ (by omega : 0 < p')]
        rw [hfm]
        have hmeq : (m : ℝ) = (p' : ℝ) * (q' : ℝ) := by exact_mod_cast hmpq
        refine ⟨?_, ?_, hq'.one_le, hdvd⟩
        · rw [div_lt_iff₀ hppos]; linarith [hmS.2.1]
        · rw [le_div_iff₀ hppos]; linarith [hmS.2.2.1]
      have hres := card_nat_congr_one_le hab (by omega : 0 < p) himg
      have hdiff : (x / (p : ℝ) - (x - H) / (p : ℝ)) / (p : ℝ) = H / (p : ℝ) ^ 2 := by
        field_simp [hppos.ne']; ring
      linarith
    calc (S2a.card : ℝ)
        ≤ ∑ p ∈ Finset.Icc ⌈z⌉₊ T, (H / (p : ℝ) ^ 2 + 1) :=
          le_trans hcard_le (Finset.sum_le_sum hterm)
      _ = H * (∑ p ∈ Finset.Icc ⌈z⌉₊ T, (1 : ℝ) / (p : ℝ) ^ 2) + ((Finset.Icc ⌈z⌉₊ T).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ H * (2 / z) + (T : ℝ) := by
          have hs1 := sum_inv_sq_le_two_div_z (N := T) hz
          have hs2 : ((Finset.Icc ⌈z⌉₊ T).card : ℝ) ≤ (T : ℝ) := by
            have hle : (Finset.Icc ⌈z⌉₊ T).card ≤ T := by
              rw [Nat.card_Icc]
              have hz2 : 2 ≤ ⌈z⌉₊ := by
                have : (2 : ℝ) ≤ (⌈z⌉₊ : ℝ) := le_trans hz (Nat.le_ceil z)
                exact_mod_cast this
              omega
            exact_mod_cast hle
          nlinarith
      _ ≤ 2 * H / z + x ^ ((1 : ℝ) / 3) := by
          have hT : (T : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le hx13_pos.le
          have : H * (2 / z) = 2 * H / z := by ring
          linarith
  -- Subcase 2b: x^{1/3} < p < q, write q = 1 + t * p, m = t * p^2 + p
  have hS2b : (S2b.card : ℝ) ≤ x ^ ((1 : ℝ) / 3) + 2 * H * x ^ (-(1 : ℝ) / 3) := by
    let Fiber (t : ℕ) : Finset ℕ :=
      S2b.filter fun m => m = t * m.minFac ^ 2 + m.minFac
    have hbi : S2b ⊆ (Finset.Icc 1 T).biUnion Fiber := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hmS := Finset.mem_filter.mp hm'.1
      have hmpos : 0 < m := (Finset.mem_Icc.mp hmS.1).1
      obtain ⟨p, q, hp, hq, hlt, hmpq, hdvd, hminp⟩ :=
        sqf_noncyclic_P2_factor hmpos hmS.2.2.2.2.1 hmS.2.2.2.2.2.1 hmS.2.2.2.2.2.2
      have hpT : T < p := by rw [← hminp]; exact hm'.2
      have hpgt : x ^ ((1 : ℝ) / 3) < (p : ℝ) := by
        have hfl := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 3))
        have hleR : ((T : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast (show T + 1 ≤ p by omega)
        linarith
      rcases hdvd with ⟨t, ht⟩
      have hq_eq : q = t * p + 1 := by
        have hq1 := hq.one_le
        have ht' : q - 1 = t * p := by rw [ht, mul_comm]
        omega
      have htpos : 1 ≤ t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        subst ht0'
        omega
      have hm_eq : m = t * m.minFac ^ 2 + m.minFac := by
        rw [hminp, hmpq, hq_eq]; ring
      have ht_le_T : t ≤ T := by
        apply Nat.le_floor
        have hp2 : x ^ ((2 : ℝ) / 3) < (p : ℝ) ^ 2 := by
          rw [← rpow_one_third_sq hxpos.le]
          exact pow_lt_pow_left₀ hpgt hx13_pos.le (by norm_num)
        have htp2 : (t : ℝ) * (p : ℝ) ^ 2 < x := by
          have hmR : (m : ℝ) = (t : ℝ) * (p : ℝ) ^ 2 + (p : ℝ) := by
            rw [hminp] at hm_eq; exact_mod_cast hm_eq
          have hmx : (m : ℝ) ≤ x := hmS.2.2.1
          have hppos : (0 : ℝ) < (p : ℝ) := by linarith
          linarith
        have htx : (t : ℝ) * x ^ ((2 : ℝ) / 3) < x := by
          calc (t : ℝ) * x ^ ((2 : ℝ) / 3)
              < (t : ℝ) * (p : ℝ) ^ 2 := mul_lt_mul_of_pos_left hp2 (by exact_mod_cast htpos)
            _ < x := htp2
        have hprod : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 3)]
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_Icc.mpr ⟨htpos, ht_le_T⟩,
         Finset.mem_filter.mpr ⟨hm, hm_eq⟩⟩
    have hcard_le : (S2b.card : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, ((Fiber t).card : ℝ) := by
      have h1 := le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
      exact_mod_cast h1
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        ((Fiber t).card : ℝ) ≤ 1 + H / Real.sqrt ((t : ℝ) * x) := by
      intro t ht
      have htpos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
      let U : Finset ℕ := (Fiber t).image Nat.minFac
      have hinj : Set.InjOn Nat.minFac (Fiber t) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h₁ : m₁ = t * m₁.minFac ^ 2 + m₁.minFac := (Finset.mem_filter.mp hm₁).2
        have h₂ : m₂ = t * m₂.minFac ^ 2 + m₂.minFac := (Finset.mem_filter.mp hm₂).2
        rw [h₁, h₂, heq]
      have hcard_eq : (Fiber t).card = U.card := (Finset.card_image_of_injOn hinj).symm
      rw [hcard_eq]
      refine card_nat_quad_fiber_le hx hH1 hHx htpos fun u hu => ?_
      rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
      have hm' := Finset.mem_filter.mp hm
      have hm2b := Finset.mem_filter.mp hm'.1
      have hmS := Finset.mem_filter.mp hm2b.1
      have hpgt : x ^ ((1 : ℝ) / 3) < (m.minFac : ℝ) := by
        have hfl := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 3))
        have hleR : ((T : ℝ) + 1) ≤ (m.minFac : ℝ) := by
          exact_mod_cast (show T + 1 ≤ m.minFac by have := hm2b.2; omega)
        linarith
      have hmR : (m : ℝ) = (t : ℝ) * (m.minFac : ℝ) ^ 2 + (m.minFac : ℝ) := by
        exact_mod_cast hm'.2
      exact ⟨lt_trans hx13_gt1 hpgt, hmR ▸ hmS.2.1, hmR ▸ hmS.2.2.1⟩
    calc (S2b.card : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 T, (1 + H / Real.sqrt ((t : ℝ) * x)) :=
          le_trans hcard_le (Finset.sum_le_sum hterm)
      _ = (T : ℝ) + (H / Real.sqrt x) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro t _
          rw [Real.sqrt_mul (Nat.cast_nonneg t)]
          ring
      _ ≤ (T : ℝ) + (H / Real.sqrt x) * (2 * Real.sqrt T) := by
          gcongr
          exact sum_inv_sqrt_Icc_le T
      _ ≤ x ^ ((1 : ℝ) / 3) + 2 * H * x ^ (-(1 : ℝ) / 3) := by
          have hT : (T : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le hx13_pos.le
          have hsqrtT : Real.sqrt T ≤ x ^ ((1 : ℝ) / 6) := by
            calc Real.sqrt T ≤ Real.sqrt (x ^ ((1 : ℝ) / 3)) := Real.sqrt_le_sqrt hT
              _ = x ^ ((1 : ℝ) / 6) := sqrt_rpow_one_third hxpos.le
          have hfrac : H / Real.sqrt x * (2 * Real.sqrt T) ≤ 2 * H * x ^ (-(1 : ℝ) / 3) := by
            calc H / Real.sqrt x * (2 * Real.sqrt T)
                ≤ H / Real.sqrt x * (2 * x ^ ((1 : ℝ) / 6)) := by gcongr
              _ = 2 * H * (x ^ ((1 : ℝ) / 6) / Real.sqrt x) := by ring
              _ = 2 * H * x ^ (-(1 : ℝ) / 3) := by rw [rpow_one_third_mul_neg hxpos]
          linarith
  have hunion : (S.card : ℝ) ≤ (S2a.card : ℝ) + (S2b.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hcover) (Finset.card_union_le S2a S2b)
    exact_mod_cast h1
  linarith

/-- **Lemma 1 of the manuscript** (proved 100% from scratch with 0 `sorry` and 0 external axioms):
for all reals `x ≥ 10`, `1 ≤ H ≤ x / 2`, and `z ≥ 2`,
  `N_2^*(x - H, H; z) ≤ 4H/z + 4x^{1/3} + 4Hx^{-1/3}`. -/
theorem lemma1_noncyclic_P2 {x H z : ℝ} (hx : 10 ≤ x) (hH1 : 1 ≤ H) (hHx : H ≤ x / 2)
    (hz : 2 ≤ z) :
    (N2Star x H z : ℝ) ≤ 4 * H / z + 4 * x ^ ((1 : ℝ) / 3) + 4 * H * x ^ (-(1 : ℝ) / 3) := by
  have hsub : N2StarSet x H z ⊆ NonSquarefreeSet x H z ∪ SqfNonCyclicP2Set x H z := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hI, h1, h2, h3, h4 | h5⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, h1, h2, h3, h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, h1, h2, h3, h5⟩)
  have hcard : (N2Star x H z : ℝ) ≤ ((NonSquarefreeSet x H z).card : ℝ) + ((SqfNonCyclicP2Set x H z).card : ℝ) := by
    unfold N2Star
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hb1 := card_nonSquarefree_le hx hH1 hHx hz
  have hb2 := card_sqf_noncyclic_P2_le hx hH1 hHx hz
  have hrew : 2 * H / z + 2 * H / z = 4 * H / z := by ring
  linarith

end CyclicNumbers
