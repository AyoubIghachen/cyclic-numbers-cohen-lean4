# Lean 4 Formalization: Cyclic Numbers in Short Intervals and Conjectures of Cohen

This directory contains the complete Lean 4 + Mathlib (`v4.37.0-rc1`) formal verification
of all original theorems and finite base cases in `manuscript_jis_cyclic_numbers.tex`
(0 `sorry`, 0 custom axioms, 0 `native_decide`).

## Modules

- `LeanProofs/Szele.lean`: Szele's criterion (`gcd(n, φ(n)) = 1`), equivalence with
  squarefreeness and `∀ p q ∣ n` distinct primes `¬(p ∣ q - 1)`, Bertrand bound
  `c_{n+1} < 2 c_n`, and kernel-verified exact prefix `c_1, ..., c_48 ≤ 133`.
- `LeanProofs/Lemma1.lean`: 100% axiom-free, hypothesis-free proof of **Lemma 1**
  (`N_2^*(x - H, H; z) ≤ 4H/z + 4x^{1/3} + 4Hx^{-1/3}`).
- `LeanProofs/ShortIntervals.lean`: Combinatorial partition of the Iwaniec–Laborde sieve
  survivor set (`sieveSurvivors_le_cyclic_add_N2Star`), **Theorem 2**, and all five parts
  of **Corollary 4** (Conjectures 6, 7, 19 existence, 20 cyclic-cyclic, 23, 24, 25, 44,
  46 for `t ∈ (0, 0.55)`, 47, 49, and 50).
- `LeanProofs/Additive.lean`: **Theorem 6** (Conjecture 54, Ishikawa) and **Theorem 7**
  (Conjecture 56, sum-3 vs. sum-2) for all `n`, with all 9 + 34 finite cases kernel-verified.
- `LeanProofs/Panaitopol.lean`: **Theorem 8** (Conjecture 59, Panaitopol): disproof at
  `(3, 4)`, infinite family along `{3^k r}`, all 8 missed `m = 4` exceptions, equality at
  `(5, 7)`, `h = 12` check, uniform bound `m / c_m ≤ 4 / 5`, and rectified finiteness.
- `LeanProofs/Limits.lean`: **Theorem 10** (Conjectures 60 Vrba and 61 Hassani).
- `LeanProofs.lean`: Full `#print axioms` audit of all 20 verified theorems.

## Verification

```powershell
lake build --offline
```
