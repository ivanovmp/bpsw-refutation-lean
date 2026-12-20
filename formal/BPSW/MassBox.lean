import BPSW.BoxPrime

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic

namespace BPSW.MassBox

open BPSW.NegFifteenFullNeighbours

variable {s m n : ℕ}

theorem selector (n : ℕ) : Residues n ↔ n % 120120 = 20021 := by
  change Residues n ↔ Nat.ModEq (8*(3*(5*(7*(11*13))))) n 20021
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 (3*(5*(7*(11*13))))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 (7*(11*13))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 (11*13)),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 11 13)]
  rfl

theorem phi : Nat.totient 120120 = 23040 := by
  rw [show (120120:ℕ) = 8*(3*(5*(7*(11*13)))) by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 (3*(5*(7*(11*13))))),
    Nat.totient_mul (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    Nat.totient_mul (by decide : Nat.Coprime 5 (7*(11*13))),
    Nat.totient_mul (by decide : Nat.Coprime 7 (11*13)),
    Nat.totient_mul (by decide : Nat.Coprime 11 13),
    show (8:ℕ) = 2^3 by decide,Nat.totient_prime_pow Nat.prime_two (by decide),
    Nat.totient_prime (by decide : Nat.Prime 3),Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7),Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 13)]
  decide

noncomputable def F (s m n : ℕ) : ℝ :=
  if n % 120120 = 20021 then BoxWeight.weight (choices s m) (2*s) (n-1) else 0

noncomputable def center (s m : ℕ) := BoxPrime.mass s m / 23040
noncomputable def scale (n : ℕ) := Real.log (↑(2*n:ℕ):ℝ)/(n:ℝ)
def primes (n : ℕ) := (Finset.Ioc n (2*n)).filter Nat.Prime

theorem prime_sum (h : X s m = 2*n) :
    ∑ p ∈ primes n, F s m p = BoxPrime.sum s m := by
  rw [BoxPrime.sum,BoxRange.primes,h,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    primes,← Finset.filter_filter]
  conv_rhs => rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by simp only [selector,F]

theorem lower (hn : 0 < n) (h : X s m = 2*n)
    (hp : center s m/8 ≤ scale n*∑ p ∈ primes n, F s m p) :
    BoxPrime.Lower (1/368640) s m := by
  rw [center,scale,prime_sum h,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hp
  have hh : Real.log (↑(2*n:ℕ):ℝ) ≤ bits s m := by
    rw [← h,X,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have he : 0 ≤ BoxPrime.sum s m := by
    unfold BoxPrime.sum BoxWeight.weight
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [BoxPrime.Lower,h,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hp,mul_le_mul_of_nonneg_right hh he]

end BPSW.MassBox

#check @BPSW.MassBox.selector
#check @BPSW.MassBox.phi
#check @BPSW.MassBox.prime_sum
#check @BPSW.MassBox.lower
#print axioms BPSW.MassBox.selector
#print axioms BPSW.MassBox.phi
#print axioms BPSW.MassBox.prime_sum
#print axioms BPSW.MassBox.lower
