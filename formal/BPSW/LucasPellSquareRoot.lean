import BPSW.StrongLocalCriterion

/-!
A global square root of the negative discriminant from an actual strong
Lucas V-branch at a Mersenne index. The root is an explicit Pell expression;
no squarefree hypothesis or inference from local Jacobi symbols is used.
-/

namespace BPSW

open QuadraticAlgebra

set_option maxHeartbeats 3000000

section Ring

variable {R : Type*} [CommRing R]

/-- The original U,V recurrences satisfy the Pell identity in every
commutative ring. The norm proof uses their actual omega-power components. -/
theorem lucas_pell_identity (P Q : R) (k : ℕ) :
    lucasV P Q k ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 = 4 * Q ^ k := by
  let z : QuadraticAlgebra R (-Q) P := omega ^ k
  have hz : z.norm = Q ^ k := by
    change norm ((omega : QuadraticAlgebra R (-Q) P) ^ k) = Q ^ k
    rw [map_pow]
    congr 1
    simp [norm_def]
  rw [lucasV_eq_trace_omega_pow, lucasU_eq_im_omega_pow]
  change (2 * z.re + P * z.im) ^ 2 - (P ^ 2 - 4 * Q) * z.im ^ 2 = 4 * Q ^ k
  calc
    (2 * z.re + P * z.im) ^ 2 - (P ^ 2 - 4 * Q) * z.im ^ 2 = 4 * z.norm := by
      rw [norm_def]
      ring
    _ = 4 * Q ^ k := by rw [hz]

/-- A genuine V-zero forces both U and the discriminant to be units when
2 and Q are units, even over a ring with zero divisors. -/
theorem lucasV_zero_units (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q)
    (k : ℕ) (hV : lucasV P Q k = 0) :
    IsUnit (lucasU P Q k) ∧ IsUnit (P ^ 2 - 4 * Q) := by
  have hprod : (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 = -(4 * Q ^ k) := by
    have hh := lucas_pell_identity P Q k
    rw [hV] at hh
    linear_combination -hh
  have hfour : IsUnit (4 : R) := by
    convert h2.pow 2 using 1
    ring
  have hu : IsUnit ((P ^ 2 - 4 * Q) * lucasU P Q k ^ 2) := by
    rw [hprod]
    exact (hfour.mul (hQ.pow k)).neg
  have hUsq : IsUnit (lucasU P Q k ^ 2) := isUnit_of_mul_isUnit_right hu
  have hU : IsUnit (lucasU P Q k) := by
    rw [pow_two] at hUsq
    exact isUnit_of_mul_isUnit_left hUsq
  exact ⟨hU, isUnit_of_mul_isUnit_left hu⟩

/-- For an even V-zero, any explicitly supplied inverse a of U gives the
root 2*Q^t*a. Existence of the inverse is supplied by lucasV_zero_units. -/
theorem lucas_pell_root_of_even_V_zero (P Q : R) (t : ℕ) (a : R)
    (hV : lucasV P Q (2 * t) = 0) (ha : lucasU P Q (2 * t) * a = 1) :
    (2 * Q ^ t * a) ^ 2 = -(P ^ 2 - 4 * Q) := by
  have hh := lucas_pell_identity P Q (2 * t)
  have hpow : Q ^ (2 * t) = (Q ^ t) ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
  rw [hV, hpow] at hh
  linear_combination -a ^ 2 * hh - (P ^ 2 - 4 * Q) * (lucasU P Q (2 * t) * a + 1) * ha

end Ring

/-- This witness is extracted from the actual StrongLucas disjunction. The
odd part is one, the U_1 branch is impossible, and V_1 rules out stage zero. -/
theorem strongLucas_mersenne_even_V_stage {n m : ℕ} (hn : 1 < n)
    (hshape : n + 1 = 2 ^ m) (Q : ZMod n) (hS : StrongLucas n 1 Q) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ lucasV 1 Q (2 ^ r) = 0 := by
  letI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨t, e, hdec, he, hbranch⟩ := hS
  have hediv : e ∣ 2 ^ m := by
    rw [← hshape, hdec]
    exact dvd_mul_left e (2 ^ t)
  have heone : e = 1 := Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_two_right.mpr he).pow_right m) (dvd_refl e) hediv
  subst e
  simp only [mul_one] at hdec hbranch
  have htm : t = m := Nat.pow_right_injective (by decide : 2 ≤ 2) (hdec.symm.trans hshape)
  subst t
  rcases hbranch with hU | ⟨r, hr, hV⟩
  · simp only [lucasU_one] at hU
    exact False.elim (one_ne_zero hU)
  · refine ⟨r, ?_, hr, hV⟩
    by_contra hbad
    have hr0 : r = 0 := by omega
    simp only [hr0, pow_zero, lucasV_one] at hV
    exact one_ne_zero hV

/-- The same global V-stage gives a unit U and the displayed canonical
ZMod inverse formula for a global root of the negative discriminant. -/
theorem strongLucas_mersenne_pell_root_formula {n m : ℕ}
    (hn : 1 < n) (ho : Odd n) (hshape : n + 1 = 2 ^ m)
    (Q : ZMod n) (hQ : IsUnit Q) (hS : StrongLucas n 1 Q) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ lucasV 1 Q (2 ^ r) = 0 ∧
      IsUnit (lucasU 1 Q (2 ^ r)) ∧
      (2 * Q ^ (2 ^ (r - 1)) * (lucasU 1 Q (2 ^ r))⁻¹) ^ 2 = -(1 - 4 * Q) := by
  obtain ⟨r, hr1, hrm, hV⟩ := strongLucas_mersenne_even_V_stage hn hshape Q hS
  have h2 : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr ho)
  have hU := (lucasV_zero_units 1 Q h2 hQ (2 ^ r) hV).1
  have hi : 2 * (2 ^ (r - 1)) = 2 ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr1]
  refine ⟨r, hr1, hrm, hV, hU, ?_⟩
  have hh := lucas_pell_root_of_even_V_zero 1 Q (2 ^ (r - 1))
    (lucasU 1 Q (2 ^ r))⁻¹ (by simpa only [hi] using hV)
    (by simpa only [hi] using ZMod.mul_inv_of_unit (lucasU 1 Q (2 ^ r)) hU)
  simpa only [one_pow] using hh

theorem strongLucas_mersenne_neg_discriminant_isSquare {n m : ℕ}
    (hn : 1 < n) (ho : Odd n) (hshape : n + 1 = 2 ^ m)
    (Q : ZMod n) (hQ : IsUnit Q) (hS : StrongLucas n 1 Q) :
    IsSquare (-(1 - 4 * Q)) := by
  obtain ⟨r, _hr1, _hrm, _hV, _hU, hroot⟩ :=
    strongLucas_mersenne_pell_root_formula hn ho hshape Q hQ hS
  exact ⟨2 * Q ^ (2 ^ (r - 1)) * (lucasU 1 Q (2 ^ r))⁻¹, by rw [← pow_two, hroot]⟩

#print axioms lucas_pell_identity
#print axioms lucasV_zero_units
#print axioms lucas_pell_root_of_even_V_zero
#print axioms strongLucas_mersenne_even_V_stage
#print axioms strongLucas_mersenne_pell_root_formula
#print axioms strongLucas_mersenne_neg_discriminant_isSquare

end BPSW
