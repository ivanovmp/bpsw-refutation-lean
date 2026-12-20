import BPSW.StairPartition
import BPSW.StairGeometry

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairGap


variable {x y a c Q H J N u : ℕ}

theorem gap (M : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hw : Q*(y-x) ≤ x) :
    Q*(M/x - M/y) ≤ M/x + Q := by
  have hy : 0 < y := hx.trans_le hxy
  have he : y * (M/x - M/y) ≤ (y-x)*(M/x) + y := by
    have hu := Nat.div_mul_le_self M x
    have hr := Nat.mod_lt M hy
    have hh := Nat.mod_add_div M y
    rw [Nat.mul_sub,Nat.sub_mul]
    have h1 := Nat.mul_le_mul_right (M/x) hxy
    rw [mul_comm (M/x)] at hu
    omega
  apply Nat.le_of_mul_le_mul_left _ hy
  rw [mul_left_comm y Q, mul_add y]
  refine (Nat.mul_le_mul_left Q he).trans ?_
  rw [mul_add,← mul_assoc,mul_comm Q y]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hw.trans hxy)) _

theorem omitted (hj : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J)
    (hHa : H ≤ a) (hu : a < u) (huc : u ≤ c) (hw : Q*(c-a) ≤ a) :
    Q * ((Finset.Ioc (N/u) (2*N/u)) \ Finset.Ioc (N/a) (2*N/c)).card ≤ 4*J := by
  have ha := hh.trans_le hHa
  have hp := ha.trans hu
  have h1 := gap N ha hu.le
    ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_right huc a)).trans hw)
  have h2 := gap (2*N) hp huc
    ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_left hu.le c)).trans (hw.trans hu.le))

  have h3 : N/a ≤ J := by
    refine le_trans (Nat.div_le_div_left hHa hh) ?_
    rw [hj,Nat.mul_div_cancel_left _ hh]
  have h4 : 2*N/u ≤ 2*J := by
    refine le_trans (Nat.div_le_div_left (hHa.trans hu.le) hh) ?_
    rw [hj,mul_left_comm,Nat.mul_div_cancel_left _ hh]
  have he : Finset.Ioc (N/u) (2*N/u) \ Finset.Ioc (N/a) (2*N/c) ⊆
      Finset.Ioc (N/u) (N/a) ∪ Finset.Ioc (2*N/c) (2*N/u) := by
    intro v hv
    simp only [Finset.mem_sdiff,Finset.mem_Ioc,Finset.mem_union] at hv ⊢
    omega
  refine (Nat.mul_le_mul_left Q ((Finset.card_le_card he).trans (Finset.card_union_le _ _))).trans ?_
  rw [Nat.card_Ioc,Nat.card_Ioc,mul_add]
  omega

end BPSW.StairGap

#check @BPSW.StairGap.gap
#check @BPSW.StairGap.omitted
#print axioms BPSW.StairGap.gap
#print axioms BPSW.StairGap.omitted
