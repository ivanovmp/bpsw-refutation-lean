import BPSW.PrimeLucas

namespace BPSW

theorem npowBinRec_eq_pow {R : Type*} [Monoid R] (a : R) (k : ℕ) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Binary powering in the quadratic algebra computes the original Lucas U.
This transparent evaluator can be reduced by the kernel in certificates. -/
def fastLucasU (n : ℕ) (Q : ℤ) (k : ℕ) : ZMod n :=
  (npowBinRec k (QuadraticAlgebra.omega :
    QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)).im

theorem fastLucasU_spec (n : ℕ) (Q : ℤ) (k : ℕ) :
    fastLucasU n Q k = lucasU (1 : ZMod n) (Q : ZMod n) k := by
  unfold fastLucasU
  rw [npowBinRec_eq_pow, lucasU_eq_im_omega_pow]

theorem selfridgeQ_even (m : ℕ) : selfridgeQ (2 * m) = -(m : ℤ) - 1 := by
  have h := selfridge_discriminant (2 * m)
  rw [selfridgeD_even] at h
  omega

theorem selfridgeQ_odd (m : ℕ) : selfridgeQ (2 * m + 1) = (m : ℤ) + 2 := by
  have h := selfridge_discriminant (2 * m + 1)
  rw [selfridgeD_odd] at h
  omega

/-- Avoids recomputing (-1)^k while reducing a finite certificate in the kernel. -/
def fastSelfridgeQ (k : ℕ) : ℤ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) - 1 else ((k / 2 : ℕ) : ℤ) + 2

theorem fastSelfridgeQ_spec (k : ℕ) : fastSelfridgeQ k = selfridgeQ k := by
  by_cases he : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    have h := selfridgeQ_even (k / 2)
    rw [← hk] at h
    simp only [fastSelfridgeQ, if_pos he]
    exact h.symm
  · have hk : k = 2 * (k / 2) + 1 := by omega
    have h := selfridgeQ_odd (k / 2)
    rw [← hk] at h
    simp only [fastSelfridgeQ, if_neg he]
    exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem fibonacci_square_1093_residue :
    fastLucasU (1093 ^ 2) (-1) 1094 = 841610 := by
  decide

#print axioms npowBinRec_eq_pow
#print axioms fastLucasU_spec
#print axioms fastSelfridgeQ_spec
#print axioms fibonacci_square_1093_residue

end BPSW
