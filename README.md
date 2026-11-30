# Short-Interval Cyclic Numbers, Multiplicative Counterexamples, and Resolutions of Conjectures of Cohen

**Author:** Ayoub Ighachen (`ighachen.ayoub@gmail.com`)

This repository contains the manuscript, **Lean 4 + Mathlib** formal verification (0 `sorry`, 0 custom axioms, 0 `native_decide`), and Python verification scripts resolving or disproving 15 conjectures from Joel E. Cohen's paper *"Conjectures about Primes and Cyclic Numbers"* (*J. Integer Seq.* **28** (2025), Article 25.4.7) on cyclic numbers (`gcd(n, φ(n)) = 1`, [OEIS A003277](https://oeis.org/A003277)), together with an archive of earlier exploratory experiments in 2D prime geometry (`experiments/`).

---

## Main Mathematical Results

1. **Unconditional cyclic numbers in short intervals (Lemma 1 & Theorem 2):**
   - **Lemma 1 (100% elementary, formalized unconditionally in Lean 4):** For $`x \ge 10`$, $`1 \le H \le x/2`$, and $`z \ge 2`$, the count $`\mathcal{N}_2^*(x - H, H; z)`$ of integers $`m \in (x - H, x]`$ with $`P^-(m) \ge z`$ that are either non-squarefree or squarefree non-cyclic $`P_2`$ numbers satisfies:

     ```math
     \mathcal{N}_2^*(x - H, H; z) \le \frac{4H}{z} + 4x^{1/3} + 4Hx^{-1/3}.
     ```

   - **Theorem 2:** Combining Lemma 1 with the weighted sieve of Iwaniec and Laborde (1981) (via Laborde 1979) yields an absolute constant $`\kappa_0 > 0`$ such that every interval $`(x - x^{0.45}, x]`$ contains at least $`\kappa_0 x^{0.45}/\log x`$ cyclic numbers for all sufficiently large $`x`$, and hence:

     ```math
     c_{n+1} - c_n < c_{n+1}^{0.45} < 2 c_n^{0.45}
     ```

     for all sufficiently large $`n`$ — unconditionally improving the RH-conditional $`o(\sqrt{n}\log^{3/2} n)`$ bound of Campbell and Cohen (2025) strictly below the square-root barrier.

2. **Short-interval consequences (Corollary 4):**
   - Complete proofs of **Conjecture 24** ($`k`$-fold Brocard), **Conjecture 46** (strengthened to all $`t \in (0, 0.55)`$), and the general existential assertions of **Conjectures 47** (Visser) and **49** (KMSZ).
   - Asymptotic proofs (for all sufficiently large $`n`$) of **Conjectures 6** (Legendre), **7** (Desboves), **19** (Oppermann existence), **23** (Brocard), **25** (Schinzel $`P_1`$), **44** (Andrica), and **50** (Carneiro), plus the cyclic-cyclic $`k`$-fold Oppermann variant of **Conjecture 20**.

3. **Unconditional additive inequalities for all $`n`$ (Theorems 6 & 7):**
   - **Conjecture 54 (Ishikawa):** $`c_n + c_{n+1} > c_{n+2}`$ for all $`n > 2`$ (via Nagura 1952 + kernel-verified finite cases $`3 \le n \le 11`$).
   - **Conjecture 56 (Sum-3 vs. Sum-2):** $`c_n + c_{n+1} + c_{n+2} > c_{n+3} + c_{n+4}`$ for all $`n > 9`$ (via Rohrbach–Weis 1964 + kernel-verified 34 finite cases $`10 \le n \le 43`$).

4. **Disproof and rectification of the cyclic Panaitopol conjecture (Theorem 8 — Conjecture 59):**
   - Infinitely many counterexamples $`c_{3n} > c_3 c_n`$ along every geometric progression $`\{3^k r\}`$ (refuting Conjecture 59 already at $`(3, 4)`$: $`c_{12} = 29 > 15 = c_3 c_4`$).
   - Eight missed exceptions $`(4, h)`$ for $`4 \le h \le 11`$, plus exact equality $`c_{35} = 91 = c_5 c_7`$ at $`(5, 7)`$.
   - **Rectified finiteness theorem:** for $`4 \le m \le n`$, $`c_{mn} < c_m c_n`$ holds for all $`n \ge N_0`$, leaving at most finitely many exceptions.

5. **Limiting ratios (Theorem 10):**
   - Complete proofs of **Conjecture 60 (Vrba):** $`c_n / \left(\prod_{j=1}^n c_j\right)^{1/n} \to e`$, and **Conjecture 61 (Hassani):** $`\frac{1}{n}\sum_{j=1}^n c_j / \left(\prod_{j=1}^n c_j\right)^{1/n} \to e/2`$.

---

## Formal Verification in Lean 4

All original proofs, combinatorial reductions, and finite base cases are formally verified in `lean_proofs/` using **Lean 4 + Mathlib (`v4.37.0-rc1`)**:

- **20 / 20 theorems verified** with **0 `sorry`**, **0 custom `axiom`**, and **0 `native_decide`** (`LeanProofs.lean` audits `#print axioms` on all 20 theorems; every theorem depends solely on `[propext, Classical.choice, Quot.sound]`).
- **Proved 100% unconditionally from scratch (zero external hypotheses):** Szele's arithmetic equivalence (`Szele.lean`), Bertrand's bound $`c_{n+1} < 2 c_n`$, exact kernel verification of $`c_1, \dots, c_{48} \le 133`$, **Lemma 1** (`Lemma1.lean`, 839 lines), the sieve-survivor partition (`sieveSurvivors_le_cyclic_add_N2Star`), all concrete Panaitopol counterexamples/tables, and the uniform bound $`m/c_m \le 4/5`$.
- **Explicit published hypotheses:** Theorems 2, 6, 7, 8(1, 3), 10 and Corollary 4 take as explicit theorem parameters the published results of Iwaniec–Laborde (1981) / Laborde (1979), Nagura (1952), Rohrbach–Weis (1964), Erdős (1948), and Cohen (2025, Theorem 1).

### Reproduce the Lean 4 verification

```bash
cd lean_proofs
lake exe cache get   # download precompiled Mathlib oleans (first time only)
lake build
```

### Reproduce the Python numerical checks (up to 5,000,000)

```bash
python verify_all_proofs_cohen.py
python scan_cohen_conjectures.py
```

---

## Repository Structure

```text
.
├── LICENSE                             # MIT License
├── README.md                           # Project overview & verification guide
├── manuscript_jis_cyclic_numbers.tex   # Full LaTeX manuscript (pure ASCII)
├── manuscript_jis_cyclic_numbers.pdf   # Compiled manuscript PDF (13 pages)
├── verify_all_proofs_cohen.py          # Numerical verification up to 5,000,000
├── scan_cohen_conjectures.py           # Systematic scan of Cohen (2025) conjectures
├── lean_proofs/                        # Lean 4 + Mathlib formalization (20 theorems)
│   ├── LeanProofs.lean                 # Root entry point & #print axioms audit
│   ├── LeanProofs/
│   │   ├── Szele.lean                  # Szele criterion, Bertrand bound, c_1..c_48
│   │   ├── Lemma1.lean                 # Unconditional proof of Lemma 1
│   │   ├── ShortIntervals.lean         # Sieve partition, Theorem 2, Corollary 4
│   │   ├── Additive.lean               # Theorems 6 & 7 (all n + kernel tables)
│   │   ├── Panaitopol.lean             # Theorem 8 (all 3 parts)
│   │   └── Limits.lean                 # Theorem 10 (Vrba & Hassani via Cesàro)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
└── experiments/                        # Archive of earlier 2D Gaussian/Eisenstein prime geometry experiments
```

---

## AI-Assisted Research & Verification Disclosure

This work was developed through an **AI-assisted mathematical research workflow** (using large language models for proof exploration, literature cross-checking, and LaTeX/Lean drafting) paired with **rigorous independent machine verification**:

- Every original proof step and finite base case was formally checked inside the **Lean 4 kernel** (`0 sorry`, `0 custom axioms`, `0 native_decide`).
- All numerical tables and claims up to $`5 \times 10^6`$ were independently verified via Python scripts.
- All cited classical theorems (Iwaniec–Laborde 1981, Laborde 1979, Nagura 1952, Rohrbach–Weis 1964, Erdős 1948, Panaitopol 1998, Cohen 2025, Campbell–Cohen 2025, Pomerance 2026) were checked directly against primary sources.
