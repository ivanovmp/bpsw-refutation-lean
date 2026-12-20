import BPSW.MasterCrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Exponent

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.HitExponent

/-- A common multiple of the two-primary parts of the local unit group
orders also pays the two-primary part of the full exponent. -/
theorem label (S : Finset ℕ) (hS : Primes S) (A : ℕ) (hA : 0 < A)
    (h : ∀ r ∈ S, 2 ^ (r - 1).factorization 2 ∣ A) :
    2 ^ (Monoid.exponent (ZMod (modulus S))ˣ).factorization 2 ∣ A := by
  let B := ∏ r ∈ S, ordCompl[2] (r - 1)
  have hLocalPos (r : ℕ) (hr : r ∈ S) : 0 < r - 1 := Nat.sub_pos_of_lt (hS r hr).one_lt
  have hOddPart (r : ℕ) (hr : r ∈ S) : 0 < ordCompl[2] (r - 1) :=
    Nat.ordCompl_pos 2 (hLocalPos r hr).ne'
  have hB : 0 < B := Finset.prod_pos hOddPart
  have hBVal : B.factorization 2 = 0 := by
    unfold B
    rw [Nat.factorization_prod_apply (fun r hr => (hOddPart r hr).ne')]
    exact Finset.sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_ordCompl Nat.prime_two (hLocalPos r hr).ne')
  have hLocal (r : ℕ) (hr : r ∈ S) : r - 1 ∣ A * B := by
    calc
      _ = 2 ^ (r - 1).factorization 2 * ordCompl[2] (r - 1) :=
        (Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2).symm
      _ ∣ _ := mul_dvd_mul (h r hr) (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (s - 1)) hr)
  have hGlobal : Monoid.exponent (ZMod (modulus S))ˣ ∣ A * B := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    apply (split hS).injective
    rw [map_pow, map_one]
    funext r
    change (split hS x r) ^ (A * B) = 1
    letI : NeZero r.val := ⟨(hS _ r.property).ne_zero⟩
    have hc : Nat.card (ZMod r.val)ˣ = r.val - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hS _ r.property)]
    have hd := orderOf_dvd_natCard (split hS x r)
    rw [hc] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp (hd.trans (hLocal r.val r.property))
  have hExp : Monoid.exponent (ZMod (modulus S))ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hVal := ((Nat.factorization_le_iff_dvd hExp (mul_ne_zero hA.ne' hB.ne')).mpr hGlobal) 2
  rw [Nat.factorization_mul hA.ne' hB.ne', Finsupp.add_apply, hBVal, add_zero] at hVal
  exact (pow_dvd_pow 2 hVal).trans (Nat.ordProj_dvd A 2)

end BPSW.HitExponent

#check @BPSW.HitExponent.label
#print axioms BPSW.HitExponent.label
