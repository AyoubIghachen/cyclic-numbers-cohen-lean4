import LeanProofs.Szele
import Mathlib.Tactic

/-!
# Section 3: Unconditional additive inequalities for all `n` (Theorems 6 and 7)

This file formalizes Theorems 6 and 7 of the manuscript (Cohen's Conjectures 54 and 56),
taking Nagura's theorem (1952) and Rohrbach–Weis's theorem (1964) as explicit hypotheses
and verifying all finite base cases (9 cases for Theorem 6, 34 cases for Theorem 7)
directly inside the Lean 4 kernel.
-/

namespace CyclicNumbers

/-- **Theorem 6 (Resolution of Conjecture 54 of Cohen [2025])**:
under Nagura's explicit prime-interval theorem (`x ≥ 25`), `c_n + c_{n+1} > c_{n+2}` for all `n > 2`. -/
theorem theorem6_ishikawa
    (hNagura : ∀ x : ℝ, 25 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (6 : ℝ) / 5 * x) :
    ∀ n : ℕ, 2 < n → c n + c (n + 1) > c (n + 2) := by
  intro n hn
  by_cases h12 : n < 12
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [c_eq_first48 (by omega) (by omega), c_eq_first48 (by omega) (by omega),
          c_eq_first48 (by omega) (by omega)]
      decide
  · have h12' : 12 ≤ n := Nat.not_lt.mp h12
    have hcn25 : (25 : ℝ) ≤ (c n : ℝ) := by
      have hge : c 12 ≤ c n := c_mono (by omega) h12'
      rw [c_twelve] at hge
      have : (29 : ℝ) ≤ (c n : ℝ) := by exact_mod_cast hge
      linarith
    obtain ⟨p₁, hp₁, hgt₁, hle₁⟩ := hNagura (c n) hcn25
    have hcn1_le : (c (n + 1) : ℝ) ≤ (6 : ℝ) / 5 * (c n : ℝ) := by
      have h1 : c (n + 1) ≤ p₁ :=
        c_succ_le_of_isCyclicNum (by omega) (prime_isCyclicNum hp₁) (by exact_mod_cast hgt₁)
      exact le_trans (by exact_mod_cast h1) hle₁
    have hcn1_25 : (25 : ℝ) ≤ (c (n + 1) : ℝ) := by
      have : (c n : ℝ) < (c (n + 1) : ℝ) := by exact_mod_cast c_strictMono (by omega) (by omega)
      linarith
    obtain ⟨p₂, hp₂, hgt₂, hle₂⟩ := hNagura (c (n + 1)) hcn1_25
    have hcn2_le : (c (n + 2) : ℝ) ≤ (6 : ℝ) / 5 * (c (n + 1) : ℝ) := by
      have h2 : c (n + 2) ≤ p₂ :=
        c_succ_le_of_isCyclicNum (by omega) (prime_isCyclicNum hp₂) (by exact_mod_cast hgt₂)
      exact le_trans (by exact_mod_cast h2) hle₂
    have hlt_n1 : (c n : ℝ) < (c (n + 1) : ℝ) := by
      exact_mod_cast c_strictMono (by omega) (by omega)
    have hfinal : (c (n + 2) : ℝ) < (c n : ℝ) + (c (n + 1) : ℝ) := by
      linarith
    exact_mod_cast hfinal

private lemma table_thm7 : ∀ i : Fin 34,
    let k := i.1 + 10
    first48Cyclics[k - 1]'(by simp [first48Cyclics]; omega) +
    first48Cyclics[k]'(by simp [first48Cyclics]; omega) +
    first48Cyclics[k + 1]'(by simp [first48Cyclics]; omega) >
    first48Cyclics[k + 2]'(by simp [first48Cyclics]; omega) +
    first48Cyclics[k + 3]'(by simp [first48Cyclics]; omega) := by
  decide

/-- **Theorem 7 (Resolution of Conjecture 56 of Cohen [2025])**:
under Rohrbach–Weis's explicit prime-interval theorem (`x ≥ 118`),
`c_n + c_{n+1} + c_{n+2} > c_{n+3} + c_{n+4}` for all `n > 9`. -/
theorem theorem7_sum3vs2
    (hRW : ∀ x : ℝ, 118 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (14 : ℝ) / 13 * x) :
    ∀ n : ℕ, 9 < n → c n + c (n + 1) + c (n + 2) > c (n + 3) + c (n + 4) := by
  intro n hn
  by_cases h44 : n < 44
  · -- Exhaustive kernel verification of all 34 cases 10 ≤ n ≤ 43 (Table 2)
    have hi : n - 10 < 34 := by omega
    have hspec := table_thm7 ⟨n - 10, hi⟩
    have hkn : n - 10 + 10 = n := by omega
    rw [c_eq_first48 (by omega) (by omega),
        c_eq_first48 (by omega) (by omega),
        c_eq_first48 (by omega) (by omega),
        c_eq_first48 (by omega) (by omega),
        c_eq_first48 (by omega) (by omega)]
    simpa [hkn] using hspec
  · have h44' : 44 ≤ n := Nat.not_lt.mp h44
    have hstep : ∀ m : ℕ, 44 ≤ m → (c (m + 1) : ℝ) ≤ (14 : ℝ) / 13 * (c m : ℝ) := by
      intro m hm
      have hge : c 44 ≤ c m := c_mono (by omega) hm
      rw [c_fortyfour] at hge
      have hm118 : (118 : ℝ) ≤ (c m : ℝ) := by
        have : (119 : ℝ) ≤ (c m : ℝ) := by exact_mod_cast hge
        linarith
      obtain ⟨p, hp, hgt, hle⟩ := hRW (c m) hm118
      have h1 : c (m + 1) ≤ p :=
        c_succ_le_of_isCyclicNum (by omega) (prime_isCyclicNum hp) (by exact_mod_cast hgt)
      exact le_trans (by exact_mod_cast h1) hle
    have h1 := hstep n h44'
    have h2 := hstep (n + 1) (by omega)
    have h3 := hstep (n + 2) (by omega)
    have h4 := hstep (n + 3) (by omega)
    have hc3 : (c (n + 3) : ℝ) ≤ ((14 : ℝ) / 13) ^ 3 * (c n : ℝ) := by linarith
    have hc4 : (c (n + 4) : ℝ) ≤ ((14 : ℝ) / 13) ^ 4 * (c n : ℝ) := by linarith
    have hpos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos (by omega)
    have hlt1 : (c n : ℝ) < (c (n + 1) : ℝ) := by
      exact_mod_cast c_strictMono (by omega) (by omega)
    have hlt2 : (c (n + 1) : ℝ) < (c (n + 2) : ℝ) := by
      exact_mod_cast c_strictMono (by omega) (by omega)
    have hsum_lt : (c (n + 3) : ℝ) + (c (n + 4) : ℝ) < (c n : ℝ) + (c (n + 1) : ℝ) + (c (n + 2) : ℝ) := by
      have hcoeff : ((14 : ℝ) / 13) ^ 3 + ((14 : ℝ) / 13) ^ 4 < 3 := by norm_num
      nlinarith
    exact_mod_cast hsum_lt

end CyclicNumbers
