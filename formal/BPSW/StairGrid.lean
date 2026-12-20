import BPSW.StairGap

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairGrid


open BPSW.StairPartition

def edge (H Q j : ℕ) := H + j*(H/Q)
def strip (H Q j : ℕ) := Finset.Ioc (edge H Q j) (edge H Q (j+1))

variable {H J Q j N : ℕ}

theorem bands (hQ : Q ∣ H) (f : ℕ → ℝ) :
    (∑ u ∈ Finset.Ioc H (2*H), f u) =
      ∑ j ∈ Finset.range Q, ∑ u ∈ strip H Q j, f u := by
  have hg : Monotone (edge H Q) := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hh := telescope f (edge H Q) hg (Nat.zero_le Q)
  rw [show edge H Q 0 = H by simp [edge],show edge H Q Q = 2*H by
    rw [edge,Nat.mul_div_cancel' hQ,two_mul],← Finset.range_eq_Ico] at hh
  exact hh

theorem limits (hh : 0 < H) (hQ : Q ∣ H) (hj : j < Q) :
    H ≤ edge H Q j ∧ edge H Q j < edge H Q (j+1) ∧ edge H Q (j+1) ≤ 2*H ∧
    Q*(edge H Q (j+1)-edge H Q j) = H := by
  have he := Nat.mul_div_cancel' hQ
  have hp : 0 < H/Q := Nat.pos_of_mul_pos_left (show 0 < Q*(H/Q) by omega)
  have hl := Nat.mul_le_mul_right (H/Q) hj
  change (j+1)*(H/Q) ≤ Q*(H/Q) at hl
  have hx : edge H Q (j+1) = edge H Q j + H/Q := by rw [edge,edge,add_mul,one_mul,add_assoc]
  rw [hx,Nat.add_sub_cancel_left,he]
  unfold edge
  rw [add_mul,one_mul] at hl
  omega

end BPSW.StairGrid

#check @BPSW.StairGrid.bands
#check @BPSW.StairGrid.limits
#print axioms BPSW.StairGrid.bands
#print axioms BPSW.StairGrid.limits
