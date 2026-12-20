import BPSW.StrongLocalCriterion

/-!
Norm-one involutions in quadratic algebras over odd prime powers are exactly
the scalar signs. This remains valid when the discriminant is divisible by
the prime. No field structure is assumed on the quadratic algebra.
-/

namespace BPSW

open QuadraticAlgebra

theorem primePower_isUnit_of_reduction_ne_zero {p E : ℕ}
    (hp : Nat.Prime p) (hE : 0 < E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  letI : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have hrep : (x.val : ZMod (p ^ E)) = x := ZMod.natCast_zmod_val x
  have hnd : ¬ p ∣ x.val := by
    intro hd
    have hh := congrArg (ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p)) hrep
    rw [map_natCast, (ZMod.natCast_eq_zero_iff x.val p).mpr hd] at hh
    exact hx hh.symm
  rw [← hrep]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hE).mpr hnd

/-- Odd prime-power scalar rings have exactly the two square roots of 1. -/
theorem primePower_sq_eq_one_iff {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (x : ZMod (p ^ E)) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))).ne_zero
  constructor
  · intro hsq
    have hres : (f x) ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg f hsq
    have hprod : (x - 1) * (x + 1) = 0 := by
      calc
        (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
        _ = 0 := by rw [hsq, sub_self]
    rcases sq_eq_one_iff.mp hres with hplus | hminus
    · left
      have hu : IsUnit (x + 1) := by
        apply primePower_isUnit_of_reduction_ne_zero hp hE
        change f (x + 1) ≠ 0
        rw [map_add, map_one, hplus]
        simpa only [one_add_one_eq_two] using htwo
      have hz : x - 1 = 0 := by
        apply hu.mul_right_cancel
        rw [zero_mul]
        exact hprod
      exact sub_eq_zero.mp hz
    · right
      have hu : IsUnit (x - 1) := by
        apply primePower_isUnit_of_reduction_ne_zero hp hE
        change f (x - 1) ≠ 0
        rw [map_sub, map_one, hminus]
        have hh : (-1 : ZMod p) - 1 = -(2 : ZMod p) := by ring
        rw [hh]
        exact neg_ne_zero.mpr htwo
      have hz : x + 1 = 0 := by
        apply hu.mul_left_cancel
        rw [mul_zero]
        exact hprod
      exact eq_neg_iff_add_eq_zero.mpr hz
  · rintro (rfl | rfl) <;> simp

/-- Norm one and square one force a quadratic element to be scalar whenever
2 is a unit. No discriminant or root-parameter restriction is needed. -/
theorem quad_eq_scalar_of_norm_one_sq_one {R : Type*} [CommRing R] {a b : R}
    (h2 : IsUnit (2 : R)) (y : QuadraticAlgebra R a b)
    (hnorm : y.norm = 1) (hsq : y ^ 2 = 1) :
    y = algebraMap R _ y.re := by
  have hy : IsUnit y := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (by rw [hnorm]; exact isUnit_one)
  have hstar : y * star y = 1 := by
    rw [← algebraMap_norm_eq_mul_star, hnorm, map_one]
  have heq : y = star y := by
    apply hy.mul_left_cancel
    rw [← pow_two, hsq, hstar]
  have hi : y.im = 0 := quad_im_zero_of_eq_star h2 y heq
  ext <;> simp [algebraMap_eq, hi]

theorem primePower_norm_one_sq_eq_one {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    {a b : ZMod (p ^ E)} (y : QuadraticAlgebra (ZMod (p ^ E)) a b)
    (hnorm : y.norm = 1) (hsq : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have h2 : IsUnit (2 : ZMod (p ^ E)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
  have hy := quad_eq_scalar_of_norm_one_sq_one h2 y hnorm hsq
  have hre : y.re ^ 2 = 1 := by
    apply QuadraticAlgebra.algebraMap_injective (a := a) (b := b)
    rw [map_pow, map_one, ← hy]
    exact hsq
  rcases (primePower_sq_eq_one_iff hp hp2 hE y.re).mp hre with hplus | hminus
  · left
    rw [hy, hplus, map_one]
  · right
    rw [hy, hminus, map_neg, map_one]

/-- The actual quotient of the two conjugate roots has norm one. -/
theorem lucasRatio_norm {R : Type*} [CommRing R] (P Q : R) (hQ : IsUnit Q) :
    QuadraticAlgebra.norm (lucasRatio P Q hQ : QuadraticAlgebra R (-Q) P) = 1 := by
  let A := QuadraticAlgebra R (-Q) P
  have hmul : (lucasRatio P Q hQ : A) * star (omega : A) = omega := by
    have hh := congrArg (fun u : Aˣ => (u : A))
      (div_mul_cancel (lucasOmegaUnit P Q hQ) (lucasStarOmegaUnit P Q hQ))
    simpa only [lucasRatio, Units.val_mul, coe_lucasOmegaUnit, coe_lucasStarOmegaUnit] using hh
  have hw : QuadraticAlgebra.norm (omega : A) = Q := by
    simp [QuadraticAlgebra.norm_def, omega]
  apply hQ.mul_right_cancel
  rw [one_mul]
  calc
    QuadraticAlgebra.norm (lucasRatio P Q hQ : A) * Q =
        QuadraticAlgebra.norm ((lucasRatio P Q hQ : A) * star (omega : A)) := by
      rw [map_mul, QuadraticAlgebra.norm_star, hw]
    _ = Q := by rw [hmul, hw]

#print axioms primePower_sq_eq_one_iff
#print axioms quad_eq_scalar_of_norm_one_sq_one
#print axioms primePower_norm_one_sq_eq_one
#print axioms lucasRatio_norm

end BPSW
