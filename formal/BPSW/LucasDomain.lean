import BPSW.ComponentImplications
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic

/-!
Over an integral domain, the ordinary Lucas condition cannot gain extra
acceptances relative to the original strong condition. This proves a conditional
prime completeness bridge; it does not assert the prime-index Lucas congruence.
-/

namespace BPSW

/-- Repeated factoring U_(2m)=U_m*V_m in a domain yields an original strong branch. -/
theorem ordinary_lucas_power_implies_strong {R : Type*} [CommRing R] [IsDomain R]
    (P Q : R) (t e : ℕ) (h : lucasU P Q (2 ^ t * e) = 0) :
    lucasU P Q e = 0 ∨ ∃ r : ℕ, r < t ∧ lucasV P Q (2 ^ r * e) = 0 := by
  induction t with
  | zero => exact Or.inl (by simpa using h)
  | succ t ih =>
      have hprod : lucasU P Q (2 ^ t * e) * lucasV P Q (2 ^ t * e) = 0 := by
        rw [← lucasU_double]
        have hi : 2 * (2 ^ t * e) = 2 ^ (t + 1) * e := by rw [pow_succ]; ring
        rwa [hi]
      rcases mul_eq_zero.mp hprod with hU | hV
      · rcases ih hU with he | ⟨r, hrt, hr⟩
        · exact Or.inl he
        · exact Or.inr ⟨r, Nat.lt_succ_of_lt hrt, hr⟩
      · exact Or.inr ⟨t, Nat.lt_succ_self t, hV⟩

/-- For prime moduli, ordinary Lucas acceptance implies strong Lucas acceptance.
All parameters are allowed; only the absence of zero divisors is used. -/
theorem prime_ordinaryLucas_implies_strongLucas {p : ℕ} (hp : Nat.Prime p)
    {P Q : ZMod p} (h : OrdinaryLucas p P Q) : StrongLucas p P Q := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, e, he, hpe⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  refine ⟨t, e, hpe, he, ordinary_lucas_power_implies_strong P Q t e ?_⟩
  change lucasU P Q (p + 1) = 0 at h
  rwa [hpe] at h

theorem prime_strongLucas_iff_ordinaryLucas {p : ℕ} (hp : Nat.Prime p)
    (P Q : ZMod p) : StrongLucas p P Q ↔ OrdinaryLucas p P Q :=
  ⟨strongLucas_implies_ordinaryLucas, prime_ordinaryLucas_implies_strongLucas hp⟩

#print axioms ordinary_lucas_power_implies_strong
#print axioms prime_ordinaryLucas_implies_strongLucas
#print axioms prime_strongLucas_iff_ordinaryLucas

end BPSW
