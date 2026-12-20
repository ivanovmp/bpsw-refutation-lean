import BPSW.JointHeight

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointRate

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

theorem tag {w L n v k b : ℕ} (hw : 10 ≤ w) (hv : v ≤ w^101)
    (hk : k ≤ w^801) (hb : b ≤ w) (hn : n ≤ w) (hp : L ≤ w) :
    (8+2*L)*v^8+b*k+n+v^8 ≤ w^1000 ∧ 1+v+L*v^8+2*SieveDyadic.bits v ≤ w^1000 := by
  have hw' : 0 < w := by omega
  have he : v^8 ≤ w^808 := by
    rw [show 808 = 101*8 by decide,pow_mul]
    exact Nat.pow_le_pow_left hv _
  have hx : v^7 ≤ w^808 := (Nat.pow_le_pow_left hv 7).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right hw' (by decide))
  have hl : b*k ≤ w^808 := (Nat.mul_le_mul hb hk).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide))
  have hu : v ≤ w^808 := hv.trans (Nat.pow_le_pow_right hw' (by decide))
  have hh : w ≤ w^808 := Nat.le_self_pow (by decide) _
  have hy : L*v^8 ≤ w^809 := (Nat.mul_le_mul hp he).trans_eq (pow_succ' w 808).symm
  have ht : 10*w^809 ≤ w^1000 := (Nat.mul_le_mul_right _ hw).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide))
  have hi : 10*w^808 ≤ w^809 := (Nat.mul_le_mul_right _ hw).trans_eq (pow_succ' w 808).symm
  unfold SieveDyadic.bits
  constructor <;> linarith

theorem master {w k B C S s : ℕ} (hw : 1 ≤ w) (hk : k ≤ w^801)
    (hL : 4000*B*S ≤ w) (hm : 16*s*(C+1) ≤ w) :
    16*s*((C*k+1)*(4000*B*S)) ≤ w^804 ∧ 12*(4*B*k)*S ≤ w^804 := by
  have hw' : 0 < w := hw
  have hc : C*k+1 ≤ (C+1)*w^801 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.one_le_pow _ _ hw')
  constructor
  · refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hL)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul_right w (Nat.mul_le_mul_right _ hm)).trans
      (by rw [← pow_succ',← pow_succ]; exact Nat.pow_le_pow_right hw' (by decide))
  calc
    _ ≤ (4000*B*S)*k := by linarith only [Nat.zero_le (B*S*k)]
    _ ≤ w*w^801 := Nat.mul_le_mul hL hk
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide)

end BPSW.JointRate

#check @BPSW.JointRate.tag
#check @BPSW.JointRate.master
#print axioms BPSW.JointRate.tag
#print axioms BPSW.JointRate.master
