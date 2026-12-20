import BPSW.BaseOrderLifting
import BPSW.Executable
import Mathlib.Data.Nat.Factorization.Basic

/-!
An exact necessary-and-sufficient local criterion for the two ordinary tests
with P = 1, and hence for the actual guarded WW reference test. The ranks
and orders are the genuine previously defined group orders. The converse
uses integer prime-power divisibility, not an assumed CRT principle.
-/

namespace BPSW

/-- The prime Lucas index p - (D/p), with D = 1 - 4Q and nonzero character.
The separate coprimality hypotheses in the theorems exclude character zero. -/
def lucasPrimeIndex (Q : ℤ) (p : ℕ) : ℕ :=
  if jacobiSym (1 - 4 * Q) p = 1 then p - 1 else p + 1

theorem lucasPrimeIndex_coprime (Q : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    (lucasPrimeIndex Q p).Coprime p := by
  unfold lucasPrimeIndex
  split
  · exact (Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p)
  · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)

theorem prime_lucas_at_primeIndex {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    lucasU (1 : ZMod p) (Q : ZMod p) (lucasPrimeIndex Q p) = 0 := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  unfold lucasPrimeIndex
  split_ifs with hJ
  · exact prime_lucas_split hp hp2 Q hQ hJ
  · have hminus := (jacobiSym.eq_one_or_neg_one hDgcd).resolve_left hJ
    exact prime_ordinaryLucas_of_jacobi hp hp2 Q hminus

theorem prime_lucasRank_dvd_primeIndex {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    lucasRankMod 1 Q p hQ ∣ lucasPrimeIndex Q p := by
  apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q p
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)) hQ _).mp
  simpa only [Int.cast_one] using prime_lucas_at_primeIndex hp hp2 Q hQ hD

theorem lucasRank_primePower_eq_of_primeIndex_lift {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hE : 0 < E)
    (hlift : lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E))
      (lucasPrimeIndex Q p) = 0) :
    lucasRankMod 1 Q (p ^ E) (hQ.pow_right E) = lucasRankMod 1 Q p hQ := by
  apply lucasRankMod_primePower_eq_of_zero hp hp2 1 Q hQ
    (lucasPrimeIndex_coprime Q hp) hE
  simpa only [Int.cast_one] using hlift

theorem lucas_eq_zero_of_local_conditions {p E m : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hE : 0 < E)
    (horder : lucasRankMod 1 Q p hQ ∣ m)
    (hlift : lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E))
      (lucasPrimeIndex Q p) = 0) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) m = 0 := by
  have hh : lucasRankMod 1 Q (p ^ E) (hQ.pow_right E) ∣ m := by
    rw [lucasRank_primePower_eq_of_primeIndex_lift hp hp2 Q hQ hE hlift]
    exact horder
  simpa only [Int.cast_one] using (lucasU_mod_eq_zero_iff_rank_dvd 1 Q (p ^ E)
    ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    (hQ.pow_right E) m).mpr hh

/-- Combining all local congruences is a theorem of integer divisibility. -/
theorem intCast_eq_zero_of_primePower (a : ℤ) (n : ℕ)
    (h : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
      (a : ZMod (p ^ E)) = 0) : (a : ZMod n) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mpr
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd a.natAbs n).mpr
  intro p E hp hdiv
  cases E with
  | zero => simp
  | succ e =>
      apply Int.natCast_dvd.mp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ (e + 1))).mp
        (h p (e + 1) hp (by omega) hdiv)

/-- The four local conditions, at every positive prime-power divisor.
Quantifying all such divisors is a redundant but exact alternative to
quantifying only the maximal power of each prime. -/
def WeakLocalConditions (n b : ℕ) (Q : ℤ) (hQ : Q.natAbs.Coprime n) : Prop :=
  ∀ (p E : ℕ) (_hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n),
    let hQp := hQ.of_dvd_right ((dvd_pow_self p hE.ne').trans hdiv)
    orderOf (b : ZMod p) ∣ n - 1 ∧
    lucasRankMod 1 Q p hQp ∣ n + 1 ∧
    (b : ZMod (p ^ E)) ^ (p - 1) = 1 ∧
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (lucasPrimeIndex Q p) = 0

theorem weak_tests_iff_local_conditions (n b : ℕ) (Q : ℤ)
    (hn : 1 < n) (ho : Odd n) (hb : b.Coprime n)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n) :
    ((b : ZMod n) ^ (n - 1) = 1 ∧ OrdinaryLucas n 1 (Q : ZMod n)) ↔
      WeakLocalConditions n b Q hQ := by
  constructor
  · rintro ⟨hF, hL⟩ p E hp hE hdiv
    have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    have hp2 : p ≠ 2 := by
      intro heq
      subst p
      obtain ⟨a, ha⟩ := ho
      obtain ⟨c, hc⟩ := hpn
      omega
    have hQp := hQ.of_dvd_right hpn
    have hDp := hD.of_dvd_right hpn
    have hFres := congrArg (ZMod.castHom hpn (ZMod p)) hF
    simp only [map_pow, map_natCast, map_one] at hFres
    have hLres := congrArg (ZMod.castHom hpn (ZMod p)) hL
    simp only [map_lucasU, map_one, map_intCast, map_zero] at hLres
    refine ⟨orderOf_dvd_of_pow_eq_one hFres, ?_,
      ProofBranch.fermat_primePower_lift hn hp hE hdiv hF, ?_⟩
    · apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q p
        (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)) hQp _).mp
      simpa only [Int.cast_one] using hLres
    · have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
        simpa only [OrdinaryLucas, Int.cast_one] using hL
      have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (lucasPrimeIndex Q p) = 0 := by
        simpa only [Int.cast_one] using prime_lucas_at_primeIndex hp hp2 Q hQp hDp
      simpa only [Int.cast_one] using ordinaryLucas_primePower_lift hp hp2 hE hdiv
        1 Q hQp hm hr
  · intro hlocal
    have hFpowers : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
        (b : ZMod (p ^ E)) ^ (n - 1) = 1 := by
      intro p E hp hE hdiv
      have hh := hlocal p E hp hE hdiv
      have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
      have hbp : (b : ℤ).natAbs.Coprime p := by
        simpa only [Int.natAbs_natCast] using hb.of_dvd_right hpn
      have hord : orderOf ((b : ℤ) : ZMod p) ∣ n - 1 := by
        simpa only [Int.cast_natCast] using hh.1
      have hlift : ((b : ℤ) : ZMod (p ^ E)) ^ (p - 1) = 1 := by
        simpa only [Int.cast_natCast] using hh.2.2.1
      simpa only [Int.cast_natCast] using
        base_pow_eq_one_of_local_conditions hp (b : ℤ) hbp hE hord hlift
    have hLpowers : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
        lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (n + 1) = 0 := by
      intro p E hp hE hdiv
      have hh := hlocal p E hp hE hdiv
      have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
      have hp2 : p ≠ 2 := by
        intro heq
        subst p
        obtain ⟨a, ha⟩ := ho
        obtain ⟨c, hc⟩ := hpn
        omega
      exact lucas_eq_zero_of_local_conditions hp hp2 Q (hQ.of_dvd_right hpn)
        hE hh.2.1 hh.2.2.2
    constructor
    · have hz : ((((b : ℤ) ^ (n - 1) - 1 : ℤ)) : ZMod n) = 0 := by
        apply intCast_eq_zero_of_primePower
        intro p E hp hE hdiv
        push_cast
        exact sub_eq_zero.mpr (hFpowers p E hp hE hdiv)
      push_cast at hz
      exact sub_eq_zero.mp hz
    · change lucasU (1 : ZMod n) (Q : ZMod n) (n + 1) = 0
      have hz : ((lucasU (1 : ℤ) Q (n + 1) : ℤ) : ZMod n) = 0 := by
        apply intCast_eq_zero_of_primePower
        intro p E hp hE hdiv
        rw [intCast_lucasU, Int.cast_one]
        exact hLpowers p E hp hE hdiv
      rwa [intCast_lucasU, Int.cast_one] at hz

theorem guarded_weak_tests_iff_local_conditions {n k : ℕ} (hg : InputGuards n k) :
    (Fermat2 n ∧ OrdinaryLucas n 1 (selfridgeQ k : ZMod n)) ↔
      WeakLocalConditions n 2 (selfridgeQ k) hg.2.2.2.2 := by
  have hn : 1 < n := by have := hg.1; omega
  have hnz : n ≠ 0 := by omega
  letI : NeZero n := ⟨hnz⟩
  have hDgcd : (selfridgeD k).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hg.2.2.2.1.1.1] at hz
    norm_num at hz
  have hD : (1 - 4 * selfridgeQ k).natAbs.Coprime n := by
    rw [selfridge_discriminant]
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hDgcd
  exact weak_tests_iff_local_conditions n 2 (selfridgeQ k) hn hg.2.1
    (Nat.coprime_two_left.mpr hg.2.1) hg.2.2.2.2 hD

/-- Exact local characterization of the guarded relational WW test. -/
theorem acceptsWW_iff_primePower_local (n : ℕ) :
    AcceptsWW n ↔ n = 2 ∨ ∃ (k : ℕ) (hg : InputGuards n k),
      WeakLocalConditions n 2 (selfridgeQ k) hg.2.2.2.2 := by
  constructor
  · rintro (htwo | ⟨k, hg, hF, hL⟩)
    · exact Or.inl htwo
    · exact Or.inr ⟨k, hg, (guarded_weak_tests_iff_local_conditions hg).mp ⟨hF, hL⟩⟩
  · rintro (htwo | ⟨k, hg, hlocal⟩)
    · exact Or.inl htwo
    · obtain ⟨hF, hL⟩ := (guarded_weak_tests_iff_local_conditions hg).mpr hlocal
      exact Or.inr ⟨k, hg, hF, hL⟩

/-- The same exact criterion for the actual total Boolean WW reference test. -/
theorem bpswWW_iff_primePower_local (n : ℕ) :
    bpswWW n = true ↔ n = 2 ∨ ∃ (k : ℕ) (hg : InputGuards n k),
      WeakLocalConditions n 2 (selfridgeQ k) hg.2.2.2.2 := by
  rw [bpswWW_spec, acceptsWW_iff_primePower_local]

#print axioms prime_lucasRank_dvd_primeIndex
#print axioms lucas_eq_zero_of_local_conditions
#print axioms intCast_eq_zero_of_primePower
#print axioms weak_tests_iff_local_conditions
#print axioms guarded_weak_tests_iff_local_conditions
#print axioms acceptsWW_iff_primePower_local
#print axioms bpswWW_iff_primePower_local

end BPSW
