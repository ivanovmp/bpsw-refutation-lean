import BPSW.FreezeMove

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeControl


structure Holds (d C x y : ℝ) : Prop where
  left : |x| ≤ C
  right : |y| ≤ C
  diff : |x-y| ≤ C*d

variable {d C B x y u v z : ℝ}

theorem sub (h : Holds d C x y) (g : Holds d B u v) : Holds d (C+B) (x-u) (y-v) := by
  refine ⟨(abs_sub _ _).trans (add_le_add h.left g.left),
    (abs_sub _ _).trans (add_le_add h.right g.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add h.diff g.diff)

theorem prod (h : Holds d C x y) (g : Holds d B u v) :
    Holds d (2*C*B) (x*u) (y*v) := by
  have hc := (abs_nonneg _).trans h.left
  have hb := (abs_nonneg _).trans g.left
  have he : C*B ≤ 2*C*B := by linarith only [mul_nonneg hc hb]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) hc).trans he
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) hc).trans he
  rw [show x*u - y*v = (x-y)*u + y*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.diff g.left (abs_nonneg _) ((abs_nonneg _).trans h.diff))
    (mul_le_mul h.right g.diff (abs_nonneg _) hc)).trans_eq (by ring)

theorem div (h : Holds d C x y) (hz : 1 ≤ z) : Holds d C (x/z) (y/z) := by
  have he (r : ℝ) : |r/z| ≤ |r| := by
    rw [abs_div,abs_of_nonneg (zero_le_one.trans hz)]
    exact div_le_self (abs_nonneg _) hz
  exact ⟨(he x).trans h.left,(he y).trans h.right,by
    rw [← sub_div]; exact (he _).trans h.diff⟩

theorem scale (h : Holds d C x y) (hz : 0 ≤ z) : Holds d (z*C) (z*x) (z*y) := by
  constructor
  · rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left h.left hz
  · rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left h.right hz
  · rw [← mul_sub,abs_mul,abs_of_nonneg hz,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.diff hz

theorem sum {α : Type*} {S : Finset α} {A f g : α → ℝ}
    (h : ∀ i ∈ S, Holds d (A i) (f i) (g i)) :
    Holds d (∑ i ∈ S, A i) (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  constructor
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).left)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).right)
  · rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).diff)

theorem mono (h : Holds d C x y) (hd : 0 ≤ d) (hc : C ≤ B) :
    Holds d B x y := ⟨h.left.trans hc,h.right.trans hc,
      h.diff.trans (mul_le_mul_of_nonneg_right hc hd)⟩

theorem zero (hd : 0 ≤ d) (hc : 0 ≤ C) : Holds d C 0 0 := by
  exact ⟨by simpa using hc,by simpa using hc,by simpa using mul_nonneg hc hd⟩

end BPSW.FreezeControl

#check @BPSW.FreezeControl.sub
#check @BPSW.FreezeControl.prod
#check @BPSW.FreezeControl.div
#check @BPSW.FreezeControl.scale
#check @BPSW.FreezeControl.sum
#check @BPSW.FreezeControl.mono
#check @BPSW.FreezeControl.zero
#print axioms BPSW.FreezeControl.sub
#print axioms BPSW.FreezeControl.prod
#print axioms BPSW.FreezeControl.div
#print axioms BPSW.FreezeControl.scale
#print axioms BPSW.FreezeControl.sum
#print axioms BPSW.FreezeControl.mono
#print axioms BPSW.FreezeControl.zero
