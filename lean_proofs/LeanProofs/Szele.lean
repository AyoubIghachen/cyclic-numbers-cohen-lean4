import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Cyclic numbers and Szele's criterion

We define cyclic numbers via Szele's arithmetic characterization `0 < n ∧ Nat.Coprime n (Nat.totient n)`,
prove the equivalence with squarefreeness and `∀ p q ∣ n` distinct primes `¬(p ∣ q - 1)`,
and establish basic properties of the increasing enumeration `c n` (1-indexed `c_n`).
-/

namespace CyclicNumbers

/-- A positive integer `n` is cyclic (every group of order `n` is cyclic)
iff `gcd(n, φ(n)) = 1` (Szele's theorem, 1947). -/
def IsCyclicNum (n : ℕ) : Prop :=
  0 < n ∧ Nat.Coprime n (Nat.totient n)

instance : DecidablePred IsCyclicNum := fun n =>
  inferInstanceAs (Decidable (0 < n ∧ Nat.Coprime n (Nat.totient n)))

lemma isCyclicNum_one : IsCyclicNum 1 := by
  decide

lemma prime_isCyclicNum {p : ℕ} (hp : p.Prime) : IsCyclicNum p := by
  refine ⟨hp.pos, ?_⟩
  rw [Nat.totient_prime hp]
  have h1 : Nat.Coprime p (p - 1) := by
    rw [Nat.coprime_comm]
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    rw [← hsub]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p - 1))
  exact h1

lemma isCyclicNum_squarefree {n : ℕ} (hn : IsCyclicNum n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  rcases hpp with ⟨k, hk⟩
  have hpn : p ∣ n := ⟨p * k, by linarith⟩
  have h2le : 2 ≤ n.factorization p := by
    rw [Nat.Prime.dvd_iff_one_le_factorization hp hn.1.ne'] at hpn
    have hpow : p ^ 2 ∣ n := ⟨k, by rw [sq]; exact hk⟩
    exact (hp.pow_dvd_iff_le_factorization hn.1.ne').mp hpow
  have hp_tot : p ∣ Nat.totient n := by
    rw [Nat.totient_eq_prod_factorization hn.1.ne']
    have hmem : p ∈ n.factorization.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    refine Finset.dvd_prod_of_mem _ hmem |> dvd_trans ?_
    have hpos : 1 ≤ n.factorization p - 1 := by omega
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (p - 1)
  have h1 : p ∣ Nat.gcd n (Nat.totient n) := Nat.dvd_gcd hpn hp_tot
  rw [hn.2.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

lemma isCyclicNum_no_prime_dvd_sub_one {n p q : ℕ} (hn : IsCyclicNum n)
    (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n) : ¬(p ∣ q - 1) := by
  intro hdvd
  have hq_tot : q - 1 ∣ Nat.totient n := by
    rw [Nat.totient_eq_prod_factorization hn.1.ne']
    have hmem : q ∈ n.factorization.support :=
      Finsupp.mem_support_iff.mpr ((hq.dvd_iff_one_le_factorization hn.1.ne').mp hqn |> Nat.ne_of_gt)
    refine dvd_trans (dvd_mul_left (q - 1) (q ^ (n.factorization q - 1))) ?_
    exact Finset.dvd_prod_of_mem _ hmem
  have hp_tot : p ∣ Nat.totient n := dvd_trans hdvd hq_tot
  have h1 : p ∣ Nat.gcd n (Nat.totient n) := Nat.dvd_gcd hpn hp_tot
  rw [hn.2.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℕ)
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp at h
    exact absurd h hp.ne_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {L : List ℕ}, p ∣ L.prod → ∃ q ∈ L, p ∣ q
  | [], h => by
    simp at h
    exact absurd h hp.ne_one
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hpa | hpt
    · exact ⟨a, by simp, hpa⟩
    · obtain ⟨q, hqt, hpq⟩ := prime_dvd_list_prod hp hpt
      exact ⟨q, by simp [hqt], hpq⟩

/-- Equivalent arithmetic formulation of Szele's criterion used throughout the paper. -/
theorem isCyclicNum_iff_squarefree_and_no_dvd {n : ℕ} :
    IsCyclicNum n ↔
      0 < n ∧ Squarefree n ∧
        ∀ p q, p.Prime → q.Prime → p ∣ n → q ∣ n → p ≠ q → ¬(p ∣ q - 1) := by
  constructor
  · intro hn
    exact ⟨hn.1, isCyclicNum_squarefree hn,
      fun p q hp hq hpn hqn _ => isCyclicNum_no_prime_dvd_sub_one hn hp hq hpn hqn⟩
  · rintro ⟨hpos, hsq, hnodvd⟩
    refine ⟨hpos, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp_tot : p ∣ Nat.totient n := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    rw [Nat.totient_eq_prod_factorization hpos.ne'] at hp_tot
    obtain ⟨q, hq_mem, hp_qterm⟩ := prime_dvd_finset_prod hp _ _ hp_tot
    have hq_fac_pos : 0 < n.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq_mem)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_mem)
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_mem)
    have hq_fac_eq_one : n.factorization q = 1 := by
      have hle : n.factorization q ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ n.factorization q := by omega
        have hsqq : q * q ∣ n := by
          rw [← sq]
          exact (hq.pow_dvd_iff_le_factorization hpos.ne').mpr h2
        exact hq.ne_one (Nat.isUnit_iff.mp (hsq q hsqq))
      omega
    dsimp only at hp_qterm
    rw [hq_fac_eq_one, Nat.sub_self, pow_zero, one_mul] at hp_qterm
    by_cases hpq : p = q
    · subst hpq
      have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_qterm
      have hp1 : 1 ≤ p := hp.one_le
      omega
    · exact hnodvd p q hp hq hpn hqn hpq hp_qterm

lemma even_gt_two_not_isCyclicNum {n : ℕ} (heven : Even n) (hgt : 2 < n) : ¬IsCyclicNum n := by
  intro hn
  have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
  rcases h2n with ⟨m, rfl⟩
  have hm1 : 1 < m := by omega
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  by_cases hq2 : q = 2
  · subst hq2
    have hsq := isCyclicNum_squarefree hn
    have h4 : 2 * 2 ∣ 2 * m := mul_dvd_mul_left 2 hqm
    have h1 := Nat.isUnit_iff.mp (hsq 2 h4)
    omega
  · have hqodd : q % 2 = 1 := by
      have := hq.eq_two_or_odd
      omega
    have h2sub : 2 ∣ q - 1 := by omega
    exact isCyclicNum_no_prime_dvd_sub_one hn Nat.prime_two hq ⟨m, rfl⟩
      (dvd_mul_of_dvd_right hqm 2) h2sub

lemma infinite_isCyclicNum : {n : ℕ | IsCyclicNum n}.Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => prime_isCyclicNum hp)

/-- 1-indexed sequence of cyclic numbers `c_1 = 1, c_2 = 2, c_3 = 3, c_4 = 5, ...`
(with `c 0 = 0` by convention). -/
noncomputable def c (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth IsCyclicNum (n - 1)

lemma c_eq_nth {n : ℕ} (hn : 1 ≤ n) : c n = Nat.nth IsCyclicNum (n - 1) := by
  simp [c, show n ≠ 0 by omega]

lemma c_isCyclicNum {n : ℕ} (hn : 1 ≤ n) : IsCyclicNum (c n) := by
  rw [c_eq_nth hn]
  exact Nat.nth_mem_of_infinite infinite_isCyclicNum (n - 1)

lemma c_pos {n : ℕ} (hn : 1 ≤ n) : 0 < c n :=
  (c_isCyclicNum hn).1

lemma c_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : c m < c n := by
  rw [c_eq_nth hm, c_eq_nth (by omega)]
  exact Nat.nth_strictMono infinite_isCyclicNum (by omega)

lemma c_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : c m ≤ c n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (c_strictMono hm hlt)

lemma c_succ_le_of_isCyclicNum {n x : ℕ} (hn : 1 ≤ n) (hx : IsCyclicNum x) (hgt : c n < x) :
    c (n + 1) ≤ x := by
  rw [c_eq_nth (by omega)]
  have hmem : x = Nat.nth IsCyclicNum (Nat.count IsCyclicNum x) :=
    (Nat.nth_count hx).symm
  rw [hmem]
  apply Nat.nth_monotone infinite_isCyclicNum
  have hcnt : n - 1 < Nat.count IsCyclicNum x := by
    by_contra hle
    have hle' : Nat.count IsCyclicNum x ≤ n - 1 := Nat.not_lt.mp hle
    have hmono := Nat.nth_monotone infinite_isCyclicNum hle'
    rw [← hmem, ← c_eq_nth hn] at hmono
    omega
  omega

/-- Every cyclic number `c_n` for `n ≥ 1` satisfies `c (n + 1) ≤ 2 * c n` and for `n ≥ 2`,
`c (n + 1) < 2 * c n` (via Bertrand's postulate, proved in Mathlib). -/
lemma c_succ_lt_two_mul {n : ℕ} (hn : 2 ≤ n) : c (n + 1) < 2 * c n := by
  have hge2 : 2 ≤ c n := by
    have h1 : c 1 < c n := c_strictMono le_rfl (by omega)
    have h0 : 0 < c 1 := c_pos le_rfl
    omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (c n) (by omega)
  have hcle : c (n + 1) ≤ p := c_succ_le_of_isCyclicNum (by omega) (prime_isCyclicNum hp) hgt
  have hpne : p ≠ 2 * c n := by
    intro heq
    have h2p : 2 ∣ p := ⟨c n, heq⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  omega

/-- Structurally recursive smallest prime divisor for `2 ≤ n < 256` (since `17^2 = 289 > 256`). -/
def minPrimeSmall (n : ℕ) : ℕ :=
  if n % 2 == 0 then 2
  else if n % 3 == 0 then 3
  else if n % 5 == 0 then 5
  else if n % 7 == 0 then 7
  else if n % 11 == 0 then 11
  else if n % 13 == 0 then 13
  else n

lemma minPrimeSmall_spec {n : ℕ} (hn2 : 2 ≤ n) (hn256 : n < 256) :
    (minPrimeSmall n).Prime ∧ minPrimeSmall n ∣ n := by
  unfold minPrimeSmall
  by_cases h2 : n % 2 = 0
  · simp [h2]; exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero h2⟩
  simp only [beq_iff_eq, h2, ↓reduceIte]
  by_cases h3 : n % 3 = 0
  · simp [h3]; exact ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero h3⟩
  simp only [h3, ↓reduceIte]
  by_cases h5 : n % 5 = 0
  · simp [h5]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero h5⟩
  simp only [h5, ↓reduceIte]
  by_cases h7 : n % 7 = 0
  · simp [h7]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero h7⟩
  simp only [h7, ↓reduceIte]
  by_cases h11 : n % 11 = 0
  · simp [h11]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero h11⟩
  simp only [h11, ↓reduceIte]
  by_cases h13 : n % 13 = 0
  · simp [h13]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero h13⟩
  simp only [h13, ↓reduceIte]
  refine ⟨?_, dvd_refl n⟩
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  have hle15 : n.minFac ≤ 15 := by nlinarith
  have hge2 : 2 ≤ n.minFac := hp.two_le
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hd
  interval_cases hmf : n.minFac <;> omega

/-- Fast computable prime factorization for small `n < 2^fuel` (`n < 256`), zero well-founded recursion. -/
def factorSmall : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ 1 then []
    else
      let p := minPrimeSmall n
      p :: factorSmall fuel (n / p)

lemma factorSmall_spec : ∀ (fuel n : ℕ), 1 ≤ n → n < 256 → n < 2 ^ fuel →
    (factorSmall fuel n).prod = n ∧ ∀ p ∈ factorSmall fuel n, p.Prime
  | 0, n, hn, _, hlt => by simp at hlt; omega
  | fuel + 1, n, hn, hn256, hlt => by
    unfold factorSmall
    by_cases h1 : n ≤ 1
    · have hn1 : n = 1 := by omega
      subst hn1; simp
    · simp only [h1, ↓reduceIte]
      obtain ⟨hp, hdvd⟩ := minPrimeSmall_spec (by omega) hn256
      have hdiv_pos : 1 ≤ n / minPrimeSmall n := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hdiv_lt256 : n / minPrimeSmall n < 256 := lt_of_le_of_lt (Nat.div_le_self _ _) hn256
      have hdiv_lt : n / minPrimeSmall n < 2 ^ fuel := by
        have h2le : 2 ≤ minPrimeSmall n := hp.two_le
        have hmul : n / minPrimeSmall n * 2 ≤ n / minPrimeSmall n * minPrimeSmall n :=
          Nat.mul_le_mul_left _ h2le
        have hmul2 : n / minPrimeSmall n * minPrimeSmall n = n := Nat.div_mul_cancel hdvd
        rw [pow_succ] at hlt
        omega
      obtain ⟨hprod, hpr⟩ := factorSmall_spec fuel (n / minPrimeSmall n) hdiv_pos hdiv_lt256 hdiv_lt
      constructor
      · simp only [List.prod_cons, hprod]
        exact Nat.mul_div_cancel' hdvd
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hmem
        · exact hp
        · exact hpr q hmem

def listNodupBool : List ℕ → Bool
  | [] => true
  | a :: t => !t.contains a && listNodupBool t

lemma listNodupBool_iff : ∀ (L : List ℕ), listNodupBool L = true ↔ L.Nodup
  | [] => by simp [listNodupBool]
  | a :: t => by
    simp [listNodupBool, List.nodup_cons, listNodupBool_iff t]

def checkFactorsCyclic (L : List ℕ) : Bool :=
  listNodupBool L && L.all fun p => L.all fun q => (p == q) || !((q - 1) % p == 0)

def isCyclicFast (n : ℕ) : Bool :=
  if n == 0 then false
  else checkFactorsCyclic (factorSmall 8 n)

lemma prime_list_prod_squarefree : ∀ (L : List ℕ),
    L.Nodup → (∀ p ∈ L, p.Prime) → Squarefree L.prod
  | [], _, _ => by simp
  | p :: t, hnd, hpr => by
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (by simp [hq])
    have ht_sq : Squarefree t.prod := prime_list_prod_squarefree t hnd.2 ht_pr
    have hcop : Nat.Coprime p t.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      obtain ⟨q, hqt, hpq⟩ := prime_dvd_list_prod hp hdvd
      have hq : q.Prime := ht_pr q hqt
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      subst heq
      exact hnd.1 hqt
    rw [List.prod_cons]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ht_sq⟩

lemma isCyclicNum_iff_isCyclicFast {n : ℕ} (hn : n < 256) :
    IsCyclicNum n ↔ isCyclicFast n = true := by
  by_cases h0 : n = 0
  · subst h0; simp [IsCyclicNum, isCyclicFast]
  · simp only [isCyclicFast, beq_iff_eq, h0, ↓reduceIte]
    have h1 : 1 ≤ n := by omega
    obtain ⟨hprod, hpr⟩ := factorSmall_spec 8 n h1 hn (by omega)
    set L := factorSmall 8 n
    rw [isCyclicNum_iff_squarefree_and_no_dvd]
    simp only [checkFactorsCyclic, Bool.and_eq_true, listNodupBool_iff, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro ⟨_, hsq, hnodvd⟩
      refine ⟨?_, ?_⟩
      · -- Nodup from squarefreeness
        clear hnodvd
        have hnd : ∀ (M : List ℕ), Squarefree M.prod → (∀ p ∈ M, p.Prime) → M.Nodup := by
          intro M
          induction M with
          | nil => intro _ _; exact List.nodup_nil
          | cons a t ih =>
            intro hsqM hprM
            rw [List.nodup_cons]
            have ha : a.Prime := hprM a (by simp)
            have htpr : ∀ q ∈ t, q.Prime := fun q hq => hprM q (by simp [hq])
            have hsqt : Squarefree t.prod := by
              rw [List.prod_cons] at hsqM
              exact Squarefree.of_mul_right hsqM
            refine ⟨?_, ih hsqt htpr⟩
            intro hat
            have ha_t : a ∣ t.prod := List.dvd_prod hat
            have hsqa : a * a ∣ (a :: t).prod := by
              rw [List.prod_cons]
              exact mul_dvd_mul_left a ha_t
            exact ha.ne_one (Nat.isUnit_iff.mp (hsqM a hsqa))
        exact hnd L (hprod.symm ▸ hsq) hpr
      · intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · right
          intro hmod
          have hdvd : p ∣ q - 1 := Nat.dvd_of_mod_eq_zero hmod
          have hpn : p ∣ n := hprod ▸ List.dvd_prod hp
          have hqn : q ∣ n := hprod ▸ List.dvd_prod hq
          exact hnodvd p q (hpr p hp) (hpr q hq) hpn hqn hpq hdvd
    · rintro ⟨hnd, hall⟩
      refine ⟨by omega, hprod ▸ prime_list_prod_squarefree L hnd hpr, ?_⟩
      intro p q hp hq hpn hqn hpq hdvd
      rw [← hprod] at hpn hqn
      obtain ⟨p', hp'L, hpp'⟩ := prime_dvd_list_prod hp hpn
      obtain ⟨q', hq'L, hqq'⟩ := prime_dvd_list_prod hq hqn
      have hp_eq : p = p' := (Nat.prime_dvd_prime_iff_eq hp (hpr p' hp'L)).mp hpp'
      have hq_eq : q = q' := (Nat.prime_dvd_prime_iff_eq hq (hpr q' hq'L)).mp hqq'
      subst hp_eq; subst hq_eq
      rcases hall p hp'L q hq'L with heq | hne
      · exact hpq heq
      · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

/-- Fast decidable exact prefix verification helper (`M < 256`). -/
def isCyclicPrefixFast (L : List ℕ) (M : ℕ) : Bool :=
  L == (List.range (M + 1)).filter isCyclicFast

lemma nth_eq_of_isCyclicPrefixFast {L : List ℕ} {M : ℕ} (hM : M < 256)
    (hpre : isCyclicPrefixFast L M = true) {i : ℕ} (hi : i < L.length) :
    Nat.nth IsCyclicNum i = L[i] := by
  have hL : L = (List.range (M + 1)).filter isCyclicFast := by
    simpa [isCyclicPrefixFast] using hpre
  have hnodup : L.Nodup := by
    rw [hL]
    exact List.Nodup.filter _ List.nodup_range
  have hsorted : L.Pairwise (· < ·) := by
    rw [hL]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have hmem_iff : ∀ x ≤ M, x ∈ L ↔ IsCyclicNum x := by
    intro x hx
    rw [hL, List.mem_filter, List.mem_range]
    rw [isCyclicNum_iff_isCyclicFast (by omega)]
    simp [Nat.lt_succ_of_le hx]
  have hleM : L[i] ≤ M := by
    have hmem : L[i] ∈ (List.range (M + 1)).filter isCyclicFast := hL ▸ List.getElem_mem hi
    rw [List.mem_filter, List.mem_range] at hmem
    omega
  have hcyc : IsCyclicNum L[i] := (hmem_iff L[i] hleM).mp (List.getElem_mem hi)
  have hcount : Nat.count IsCyclicNum L[i] = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range L[i]).filter (fun n => decide (IsCyclicNum n)) =
        (L.take i).toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, List.mem_toFinset]
      constructor
      · rintro ⟨hxlt, hxcyc⟩
        have hxM : x ≤ M := le_trans (le_of_lt hxlt) hleM
        have hxL : x ∈ L := (hmem_iff x hxM).mpr hxcyc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxL
        have hji : j < i := by
          by_contra hge
          have hge' : i ≤ j := Nat.not_lt.mp hge
          rcases eq_or_lt_of_le hge' with rfl | hlt
          · exact lt_irrefl _ hxlt
          · have := List.pairwise_iff_getElem.mp hsorted i j hi hj hlt
            omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro hxtake
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hxtake
        have hji : j < i := by omega
        have hjL : j < L.length := by omega
        have hlt : L[j] < L[i] := List.pairwise_iff_getElem.mp hsorted j i hjL hi hji
        exact ⟨hlt, (hmem_iff L[j] (le_trans (le_of_lt hlt) hleM)).mp (List.getElem_mem hjL)⟩
    have hcard : ((Finset.range L[i]).filter (fun n => decide (IsCyclicNum n))).card =
        (L.take i).toFinset.card := congrArg Finset.card hset
    simpa [List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left (le_of_lt hi)] using hcard
  have hnth := Nat.nth_count hcyc
  rwa [hcount] at hnth

/-- The exact first 48 cyclic numbers `c_1, ..., c_48` (all cyclic numbers `≤ 133`). -/
def first48Cyclics : List ℕ :=
  [1, 2, 3, 5, 7, 11, 13, 15, 17, 19,
   23, 29, 31, 33, 35, 37, 41, 43, 47, 51,
   53, 59, 61, 65, 67, 69, 71, 73, 77, 79,
   83, 85, 87, 89, 91, 95, 97, 101, 103, 107,
   109, 113, 115, 119, 123, 127, 131, 133]

lemma first48Cyclics_valid : isCyclicPrefixFast first48Cyclics 133 = true := by
  decide

lemma c_eq_first48 {n : ℕ} (hn1 : 1 ≤ n) (hn48 : n ≤ 48) :
    c n = first48Cyclics[n - 1]'(by simp [first48Cyclics]; omega) := by
  rw [c_eq_nth hn1]
  exact nth_eq_of_isCyclicPrefixFast (by omega) first48Cyclics_valid (by simp [first48Cyclics]; omega)

lemma c_one : c 1 = 1 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_two : c 2 = 2 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_three : c 3 = 3 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_four : c 4 = 5 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_five : c 5 = 7 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_seven : c 7 = 13 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_twelve : c 12 = 29 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_thirtyfive : c 35 = 91 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_fortyfour : c 44 = 119 := by rw [c_eq_first48 (by omega) (by omega)]; rfl
lemma c_fortyeight : c 48 = 133 := by rw [c_eq_first48 (by omega) (by omega)]; rfl

lemma c_odd {n : ℕ} (hn : 3 ≤ n) : Odd (c n) := by
  have hgt : 2 < c n := by
    have h3 : c 3 ≤ c n := c_mono (by omega) hn
    rw [c_three] at h3
    omega
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  exact even_gt_two_not_isCyclicNum hnot hgt (c_isCyclicNum (by omega))

lemma c_ge_two_mul_sub_three {n : ℕ} (hn : 3 ≤ n) : 2 * n - 3 ≤ c n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [c_three]
  | succ k hk ih =>
    have hlt : c k < c (k + 1) := c_strictMono (by omega) (by omega)
    have hok : Odd (c k) := c_odd hk
    have hok1 : Odd (c (k + 1)) := c_odd (by omega)
    rcases hok with ⟨a, ha⟩
    rcases hok1 with ⟨b, hb⟩
    omega

end CyclicNumbers
