import BPSW.WeakLocalCriterion
import BPSW.FastLucas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

/-!
A sufficient certificate interface for a D=5 candidate built from distinct
certified primes. No concrete prime list or BPSW counterexample is asserted.
-/

namespace BPSW

open scoped BigOperators

theorem distinct_prime_product_dvd (s : Finset ℕ) (a : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ a) :
    (∏ p ∈ s, p) ∣ a := by
  by_cases ha : a = 0
  · subst a
    exact dvd_zero _
  have hs : s ⊆ a.primeFactors := by
    intro p hps
    exact Nat.mem_primeFactors.mpr ⟨hp p hps, hd p hps, ha⟩
  exact (Finset.prod_dvd_prod_of_subset s a.primeFactors id hs).trans
    (Nat.prod_primeFactors_dvd a)

theorem intCast_zero_of_distinct_primes (s : Finset ℕ) (a : ℤ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hz : ∀ p ∈ s, (a : ZMod p) = 0) :
    (a : ZMod (∏ p ∈ s, p)) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a _).mpr
  rw [Int.natCast_dvd]
  apply distinct_prime_product_dvd s a.natAbs hp
  intro p hps
  exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (hz p hps))

theorem jacobi_prime_product_all_neg_one (s : Finset ℕ) (D : ℤ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hJ : ∀ p ∈ s, jacobiSym D p = -1) :
    jacobiSym D (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      have hp₀ := hp p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
      have hsJ : ∀ q ∈ s, jacobiSym D q = -1 := fun q hq => hJ q (Finset.mem_insert_of_mem hq)
      have hsnz : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun q hq => (hsp q hq).ne_zero)
      rw [Finset.prod_insert hps, jacobiSym.mul_right' D hp₀.ne_zero hsnz,
        hJ p (Finset.mem_insert_self p s), ih hsp hsJ, Finset.card_insert_of_notMem hps,
        pow_succ]
      ring

theorem d5_inputGuards_of_jacobi_neg_one {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    (hJ : jacobiSym 5 n = -1) : InputGuards n 0 := by
  letI : NeZero n := ⟨by omega⟩
  have hcore : SelectedCore n 0 := by
    constructor
    · simpa [selfridgeD] using hJ
    · intro j hj
      omega
  have hgcd : (5 : ℤ).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hJ] at hz
    norm_num at hz
  have hselected : Selected n 0 := by
    refine ⟨hcore, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    change ¬ (1 < (selfridgeD 0).natAbs.gcd n ∧ (selfridgeD 0).natAbs.gcd n < n)
    have hh : (selfridgeD 0).natAbs.gcd n = 1 := by
      simpa [selfridgeD, Int.gcd_eq_natAbs] using hgcd
    rw [hh]
    omega
  refine ⟨hn, ho, selectedCore_input_ne_square hcore, hselected, ?_⟩
  norm_num [selfridgeQ, selfridgeD]

theorem distinct_prime_product_not_prime (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hcard : 2 ≤ s.card) :
    ¬ Nat.Prime (∏ p ∈ s, p) := by
  obtain ⟨p, hps, q, hqs, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  intro hn
  have hpd : p ∣ ∏ r ∈ s, r := Finset.dvd_prod_of_mem id hps
  have hqd : q ∣ ∏ r ∈ s, r := Finset.dvd_prod_of_mem id hqs
  have hpN := (Nat.prime_dvd_prime_iff_eq (hp p hps) hn).mp hpd
  have hqN := (Nat.prime_dvd_prime_iff_eq (hp q hqs) hn).mp hqd
  exact hpq (hpN.trans hqN.symm)

/-- Certificate theorem in terms of genuine local orders and Lucas ranks.
H and Z need only be multiples of those local periods. -/
theorem d5_prime_product_accepts_of_local_orders (s : Finset ℕ) (H Z : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hp2 : ∀ p ∈ s, p ≠ 2)
    (hJ : ∀ p ∈ s, jacobiSym 5 p = -1)
    (hcard : 3 ≤ s.card) (hoddcard : Odd s.card)
    (hbase : ∀ p ∈ s, orderOf (2 : ZMod p) ∣ H)
    (hlucas : ∀ p ∈ s, lucasRankMod 1 (-1) p (by simp) ∣ Z)
    (hminus : H ∣ (∏ p ∈ s, p) - 1) (hplus : Z ∣ (∏ p ∈ s, p) + 1) :
    bpswWW (∏ p ∈ s, p) = true := by
  let n := ∏ p ∈ s, p
  have hnpos : 0 < n := Finset.prod_pos (fun p hps => (hp p hps).pos)
  have ho : Odd n := by
    apply Nat.coprime_two_left.mp
    exact Nat.Coprime.prod_right (fun p hps =>
      Nat.coprime_two_left.mpr ((hp p hps).odd_of_ne_two (hp2 p hps)))
  have hn3 : 3 ≤ n := by
    obtain ⟨p, hps⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hpd : p ∣ n := Finset.dvd_prod_of_mem id hps
    have hple := Nat.le_of_dvd hnpos hpd
    have hpodd := (hp p hps).odd_of_ne_two (hp2 p hps)
    obtain ⟨a, ha⟩ := hpodd
    have := (hp p hps).two_le
    omega
  have hJn : jacobiSym 5 n = -1 := by
    rw [show n = ∏ p ∈ s, p from rfl, jacobi_prime_product_all_neg_one s 5 hp hJ,
      hoddcard.neg_one_pow]
  have hg : InputGuards n 0 := d5_inputGuards_of_jacobi_neg_one hn3 ho hJn
  have hF : Fermat2 n := by
    have hz : ((((2 : ℤ) ^ (n - 1) - 1 : ℤ)) : ZMod n) = 0 := by
      apply intCast_zero_of_distinct_primes s _ hp
      intro p hps
      push_cast
      apply sub_eq_zero.mpr
      exact orderOf_dvd_iff_pow_eq_one.mp ((hbase p hps).trans hminus)
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hL : OrdinaryLucas n 1 (-1 : ZMod n) := by
    have hz : ((lucasU (1 : ℤ) (-1) (n + 1) : ℤ) : ZMod n) = 0 := by
      apply intCast_zero_of_distinct_primes s _ hp
      intro p hps
      rw [intCast_lucasU]
      exact (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p
        (Nat.coprime_two_left.mpr ((hp p hps).odd_of_ne_two (hp2 p hps)))
        (by simp) _).mpr ((hlucas p hps).trans hplus)
    simpa only [intCast_lucasU, Int.cast_one, Int.cast_neg, OrdinaryLucas] using hz
  apply (bpswWW_spec n).mpr
  refine Or.inr ⟨0, hg, hF, ?_⟩
  simpa [selfridgeQ, selfridgeD] using hL

/-- Local h,z need only be certified annihilating periods, not exact minimal
orders. This makes individual prime records cheaper to verify. -/
theorem d5_prime_product_accepts_of_local_periods (s : Finset ℕ) (H Z : ℕ)
    (h z : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hp2 : ∀ p ∈ s, p ≠ 2)
    (hJ : ∀ p ∈ s, jacobiSym 5 p = -1)
    (hcard : 3 ≤ s.card) (hoddcard : Odd s.card)
    (hbase : ∀ p ∈ s, (2 : ZMod p) ^ h p = 1)
    (hlucas : ∀ p ∈ s, lucasU (1 : ZMod p) (-1) (z p) = 0)
    (hH : ∀ p ∈ s, h p ∣ H) (hZ : ∀ p ∈ s, z p ∣ Z)
    (hminus : H ∣ (∏ p ∈ s, p) - 1) (hplus : Z ∣ (∏ p ∈ s, p) + 1) :
    bpswWW (∏ p ∈ s, p) = true := by
  apply d5_prime_product_accepts_of_local_orders s H Z hp hp2 hJ hcard hoddcard
    _ _ hminus hplus
  · intro p hps
    exact (orderOf_dvd_of_pow_eq_one (hbase p hps)).trans (hH p hps)
  · intro p hps
    have hrank : lucasRankMod 1 (-1) p (by simp) ∣ z p := by
      apply (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p
        (Nat.coprime_two_left.mpr ((hp p hps).odd_of_ne_two (hp2 p hps)))
        (by simp) _).mp
      simpa only [Int.cast_one, Int.cast_neg] using hlucas p hps
    exact hrank.trans (hZ p hps)

/-- Kernel-friendly certificate route: only local binary powers and local
binary Lucas evaluations need computation. No recurrence at n+1 is reduced. -/
theorem d5_prime_product_accepts_of_binary_certificates (s : Finset ℕ) (H Z : ℕ)
    (h z : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hp2 : ∀ p ∈ s, p ≠ 2)
    (hJ : ∀ p ∈ s, jacobiSym 5 p = -1)
    (hcard : 3 ≤ s.card) (hoddcard : Odd s.card)
    (hbase : ∀ p ∈ s, npowBinRec (h p) (2 : ZMod p) = 1)
    (hlucas : ∀ p ∈ s, fastLucasU p (-1) (z p) = 0)
    (hH : ∀ p ∈ s, h p ∣ H) (hZ : ∀ p ∈ s, z p ∣ Z)
    (hminus : H ∣ (∏ p ∈ s, p) - 1) (hplus : Z ∣ (∏ p ∈ s, p) + 1) :
    bpswWW (∏ p ∈ s, p) = true := by
  apply d5_prime_product_accepts_of_local_periods s H Z h z hp hp2 hJ hcard hoddcard
    _ _ hH hZ hminus hplus
  · intro p hps
    simpa only [npowBinRec_eq_pow] using hbase p hps
  · intro p hps
    simpa only [fastLucasU_spec, Int.cast_neg, Int.cast_one] using hlucas p hps

#print axioms intCast_zero_of_distinct_primes
#print axioms d5_inputGuards_of_jacobi_neg_one
#print axioms distinct_prime_product_not_prime
#print axioms d5_prime_product_accepts_of_local_orders
#print axioms d5_prime_product_accepts_of_local_periods
#print axioms d5_prime_product_accepts_of_binary_certificates

end BPSW
