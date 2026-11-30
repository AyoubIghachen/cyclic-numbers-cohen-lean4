import LeanProofs.Szele
import LeanProofs.Lemma1
import LeanProofs.Additive
import LeanProofs.Panaitopol
import LeanProofs.ShortIntervals
import LeanProofs.Limits

/-!
# Full Axiom Audit of All Formalized Theorems

Running `lake build --offline` verifies that every theorem below compiles with
0 `sorry` and depends ONLY on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

#print axioms CyclicNumbers.isCyclicNum_iff_squarefree_and_no_dvd
#print axioms CyclicNumbers.lemma1_noncyclic_P2
#print axioms CyclicNumbers.sieveSurvivors_le_cyclic_add_N2Star
#print axioms CyclicNumbers.theorem2_short_interval_count
#print axioms CyclicNumbers.theorem2_gap_bound
#print axioms CyclicNumbers.cor4_1_conj46
#print axioms CyclicNumbers.cor4_2_conj47
#print axioms CyclicNumbers.cor4_3_conj49
#print axioms CyclicNumbers.cor4_4_conj24
#print axioms CyclicNumbers.cor4_5_asymptotic
#print axioms CyclicNumbers.theorem6_ishikawa
#print axioms CyclicNumbers.theorem7_sum3vs2
#print axioms CyclicNumbers.theorem8_counterexample_3_4
#print axioms CyclicNumbers.theorem8_part1_infinitely_many_m3
#print axioms CyclicNumbers.theorem8_part2_missed_m4
#print axioms CyclicNumbers.theorem8_part2_equality_5_7
#print axioms CyclicNumbers.theorem8_h12_check
#print axioms CyclicNumbers.theorem8_part3_rectified_finiteness
#print axioms CyclicNumbers.theorem10_vrba
#print axioms CyclicNumbers.theorem10_hassani
