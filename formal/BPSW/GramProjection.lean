import BPSW.GramStrip

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramProjection


open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

variable {α : ℝ}

theorem identity (a : Axis b) (hx : x ∈ b.E) (hz : z ∈ cols b) :
    b.H x * col a z - col a x * b.H z = b.H a.W * num b.Δ x z := by
  have he (u : Vec) (hu : u ∈ cols b) :
      b.H u = idx a u*b.H a.W+col a u*b.H a.V := by
    rw [← b.linear]
    exact congrArg b.H (recover a hu).symm
  have ht : num b.Δ x z = -col a x*idx a z+col a z*idx a x :=
    (congrArg (num b.Δ x) (recover a hz).symm).trans (affine a hx _ _)
  rw [ht,he x (extend b hx),he z hz]
  push_cast
  ring

theorem bound (a : Axis b) (hx : x ∈ b.E) (hz : z ∈ cols b)
    (ha : 0 < α) (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α) :
    |(col a z:ℝ)| ≤ α*|(num b.Δ x z:ℝ)|+2*(b.Y:ℝ)*α := by
  have h1 := (b.short x hx).1
  have hp := zero_lt_one.trans h1
  have hj : |(col a x:ℝ)| ≤ b.Y*α := by
    rw [neg_num b.hΔ (a.left x (extend b hx)),Int.cast_neg,abs_neg] at ht
    exact ht
  obtain ⟨hz1,hz2⟩ := (GramStrip.mem.mp hz).2.1
  have he := identity a hx hz
  rw [hw,sub_eq_iff_eq_add] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_of_pos hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hp,abs_mul,
    abs_of_pos (zero_lt_one.trans hz1),mul_add,mul_left_comm (b.H x) α]
  apply add_le_add
  · exact le_of_eq (mul_assoc _ _ _)
  · calc
      _ ≤ b.Y*α*2 := mul_le_mul hj hz2 (zero_lt_one.trans hz1).le (by positivity)
      _ = 2*(b.Y:ℝ)*α := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1.le

end BPSW.GramProjection

#check @BPSW.GramProjection.identity
#check @BPSW.GramProjection.bound
#print axioms BPSW.GramProjection.identity
#print axioms BPSW.GramProjection.bound
