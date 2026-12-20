import BPSW.GramStrip
import BPSW.GramConvex

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramCuts


open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

def close (b : Base) (x z : Vec) := |num b.Δ x z| ≤ (b.Y:ℤ)
noncomputable def both (b : Base) (x y : Vec) :=
  (cols b).filter fun z => close b x z ∧ close b y z

noncomputable def slice (a : Axis b) (x y : Vec) (j : ℤ) :=
  (both b x y).filter fun z => col a z = j

noncomputable def keys (a : Axis b) (x y : Vec) (j : ℤ) :=
  (slice a x y j).image (idx a)

variable {a : Axis b} {i j : ℤ}

theorem mem_slice : z ∈ slice a x y j ↔
    (z ∈ cols b ∧ close b x z ∧ close b y z) ∧ col a z = j := by
  simp only [slice,both,Finset.mem_filter]

theorem mem_keys : i ∈ keys a x y j ↔ pt a i j ∈ cols b ∧
    close b x (pt a i j) ∧ close b y (pt a i j) := by
  constructor
  · intro hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h,hj⟩ := mem_slice.mp hz
    rw [← hj,recover a h.1]
    exact h
  · intro h
    exact Finset.mem_image.mpr ⟨_,mem_slice.mpr ⟨h,(key a i j).2⟩,(key a i j).1⟩

private theorem along (a : Axis b) (hx : x ∈ b.E) (j : ℤ) {l n r : ℤ}
    (hl : l ≤ n) (hr : n ≤ r) (h1 : close b x (pt a l j))
    (h2 : close b x (pt a r j)) : close b x (pt a n j) := by
  simp only [close,affine a hx] at h1 h2 ⊢
  exact GramConvex.int_abs _ _ hl hr h1 h2

private theorem inside (a : Axis b) (j : ℤ) {l n r : ℤ}
    (hl : l ≤ n) (hr : n ≤ r) (h1 : pt a l j ∈ cols b)
    (h2 : pt a r j ∈ cols b) : pt a n j ∈ cols b := by
  obtain ⟨hc,hs,_⟩ := GramStrip.mem.mp h1
  obtain ⟨hc',hs',_⟩ := GramStrip.mem.mp h2
  apply GramStrip.mem.mpr
  refine ⟨?_,?_,?_⟩
  · simp only [MinorPlace.clip,Finset.mem_product,Finset.mem_Icc,← abs_le,pt,point] at hc hc' ⊢
    rw [mul_comm l a.W.1,mul_comm l a.W.2] at hc
    rw [mul_comm r a.W.1,mul_comm r a.W.2] at hc'
    rw [mul_comm n a.W.1,mul_comm n a.W.2]
    exact ⟨GramConvex.int_abs _ _ hl hr hc.1 hc'.1,GramConvex.int_abs _ _ hl hr hc.2 hc'.2⟩
  · simp only [pt,b.linear] at hs hs' ⊢
    rw [mul_comm (l:ℝ) (b.H a.W)] at hs
    rw [mul_comm (r:ℝ) (b.H a.W)] at hs'
    rw [mul_comm (n:ℝ) (b.H a.W)]
    exact GramConvex.real_Ioc _ _ hl hr hs hs'
  · intro u hu
    obtain ⟨p,hp⟩ := GramStrip.reverse (a.left u (extend b hu))
    obtain ⟨q,hq⟩ := GramStrip.reverse (a.right u (extend b hu))
    use n*p+j*q
    simp only [pt,point,det] at hp hq ⊢
    linear_combination n*hp+j*hq

theorem between (a : Axis b) (hx : x ∈ b.E) (hy : y ∈ b.E) (j : ℤ) :
    GramConvex.Between (keys a x y j) := by
  intro l hl r hr n h1 h2
  obtain ⟨hc,hs,ht⟩ := mem_keys.mp hl
  obtain ⟨hc',hs',ht'⟩ := mem_keys.mp hr
  exact mem_keys.mpr ⟨inside a j h1 h2 hc hc',along a hx j h1 h2 hs hs',
    along a hy j h1 h2 ht ht'⟩

end BPSW.GramCuts

#check @BPSW.GramCuts.mem_slice
#check @BPSW.GramCuts.mem_keys
#check @BPSW.GramCuts.between
#print axioms BPSW.GramCuts.mem_slice
#print axioms BPSW.GramCuts.mem_keys
#print axioms BPSW.GramCuts.between
