import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.GramScales

private theorem scale {j Q P : ℕ} (hj : 2 ≤ j) (hq : 64 ≤ Q) (hpq : P ≤ Q) :
    (2*Q*P*3^(j+1))*(4*Q)^j ≤ Q^(4*j) := by
  have hQ3 : 6*Q*P ≤ Q^3 := calc
    _ ≤ Q*Q*Q := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hpq
    _ = _ := by ring
  have hQ2 : 12*Q ≤ Q^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ = (6*Q*P)*(12*Q)^j := by
      simp only [pow_succ 3 j, show 12*Q = 3*(4*Q) by ring, mul_pow]
      ring
    _ ≤ Q^3*(Q^2)^j := Nat.mul_le_mul hQ3 (Nat.pow_le_pow_left hQ2 _)
    _ = Q^(3+2*j) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem lower {j Q P V L u : ℕ} (hj : 2 ≤ j) (hq : 64 ≤ Q) (hpq : P ≤ Q)
    (hL : Q ≤ L) (hl : V^j*Q^(4*j) < u*(2*L)^j) :
    2*Q*(P*(3*V)^(j+1)) ≤ V*((L/Q)^j*(j.factorial*u)) := by
  let S := L/Q
  have hQ₀ : 0 < Q := by omega
  have hS : 0 < S := Nat.div_pos hL hQ₀
  have hQle : Q ≤ Q*S := Nat.le_mul_of_pos_right _ hS
  have hmod := Nat.mod_lt L hQ₀
  have hdiv := Nat.mod_add_div L Q
  change L%Q + Q*S = L at hdiv
  have hLS : L ≤ 2*(Q*S) := by omega
  have hLS' : 2*L ≤ (4*Q)*S :=
    (Nat.mul_le_mul_left 2 hLS).trans_eq (by ring)
  have hc : 2*Q*P*3^(j+1)*V^j ≤ S^j*u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*Q)^j from Nat.pow_pos (by omega))
    calc
      _ = ((2*Q*P*3^(j+1))*(4*Q)^j)*V^j := by ring
      _ ≤ Q^(4*j)*V^j := Nat.mul_le_mul_right _ (scale hj hq hpq)
      _ = V^j*Q^(4*j) := mul_comm _ _
      _ ≤ u*(2*L)^j := hl.le
      _ ≤ u*((4*Q)*S)^j := Nat.mul_le_mul_left u (Nat.pow_le_pow_left hLS' _)
      _ = _ := by rw [mul_pow]; ring
  calc
    _ = V*(2*Q*P*3^(j+1)*V^j) := by
      rw [mul_pow, pow_succ V j]
      ring
    _ ≤ V*(S^j*u) := Nat.mul_le_mul_left _ hc
    _ ≤ _ := Nat.mul_le_mul_left V (Nat.mul_le_mul_left (S^j)
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)))

theorem upper {j Q P V L u : ℕ} (hj : 2 ≤ j) (hq : 0 < Q) (hp : 0 < P)
    (hjq : 2*j.factorial ≤ Q) (hV : Q^(32*j) ≤ V) (hu : u*L^j ≤ V^j*Q^(4*j)) :
    2*(L^j*(j.factorial*u)) ≤ P*V^(j+1) := by
  have he : 4*j+1 ≤ 32*j := by omega
  have hpower : Q^(4*j+1) ≤ V := (Nat.pow_le_pow_right hq he).trans hV
  calc
    _ = (2*j.factorial)*(u*L^j) := by ring
    _ ≤ Q*(V^j*Q^(4*j)) := Nat.mul_le_mul hjq hu
    _ = V^j*Q^(4*j+1) := by rw [pow_succ]; ring
    _ ≤ V^j*V := Nat.mul_le_mul_left _ hpower
    _ = V^(j+1) := (pow_succ V j).symm
    _ ≤ _ := Nat.le_mul_of_pos_left _ hp

end BPSW.GramScales

#check @BPSW.GramScales.lower
#check @BPSW.GramScales.upper
#print axioms BPSW.GramScales.lower
#print axioms BPSW.GramScales.upper