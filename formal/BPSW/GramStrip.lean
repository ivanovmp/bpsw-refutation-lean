import BPSW.GramBasis
import BPSW.MinorPlace

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramStrip


open MinorLine GramBasis

structure Base where
  E : Finset Vec
  Δ : ℕ
  Y : ℕ
  Z : ℕ
  H : Vec → ℝ
  hΔ : 0 < Δ
  linear : ∀ u v i j, H (point u v i j) = i*H u+j*H v
  clip : ∀ x ∈ E, x ∈ MinorPlace.clip Z
  short : ∀ x ∈ E, 1 < H x ∧ H x ≤ 2
  dvd : ∀ x ∈ E, ∀ y ∈ E, (Δ:ℤ) ∣ det x y

noncomputable def cols (b : Base) := (MinorPlace.clip b.Z).filter fun z =>
  (1 < b.H z ∧ b.H z ≤ 2) ∧ ∀ x ∈ b.E, (b.Δ:ℤ) ∣ det x z

structure Axis (b : Base) where
  W : Vec
  V : Vec
  eq : det W V = (b.Δ:ℤ)
  left : ∀ z ∈ cols b, (b.Δ:ℤ) ∣ det W z
  right : ∀ z ∈ cols b, (b.Δ:ℤ) ∣ det V z

variable {b : Base} {x y z : Vec}

theorem mem : z ∈ cols b ↔ z ∈ MinorPlace.clip b.Z ∧
    (1 < b.H z ∧ b.H z ≤ 2) ∧ ∀ x ∈ b.E, (b.Δ:ℤ) ∣ det x z := Finset.mem_filter

theorem reverse {D : ℕ} (h : (D:ℤ) ∣ det x y) : (D:ℤ) ∣ det y x := by
  rw [show det y x = -det x y by unfold det; ring]
  exact dvd_neg.mpr h

theorem extend (b : Base) : b.E ⊆ cols b := fun z hz =>
  mem.mpr ⟨b.clip z hz,b.short z hz,fun x hx => b.dvd x hx z hz⟩

def col (a : Axis b) (z : Vec) := num b.Δ a.W z
def idx (a : Axis b) (z : Vec) := num b.Δ z a.V
def slope (a : Axis b) (x y : Vec) := col a y-col a x
def pt (a : Axis b) (i j : ℤ) := point a.W a.V i j

theorem recover (a : Axis b) (hz : z ∈ cols b) : pt a (idx a z) (col a z) = z :=
  reconstruct b.hΔ a.eq (reverse (a.right z hz)) (a.left z hz)

theorem affine (a : Axis b) (hx : x ∈ b.E) (i j : ℤ) :
    num b.Δ x (pt a i j) = -col a x*i+j*num b.Δ x a.V := by
  have h := extend b hx
  rw [pt,point_num b.hΔ (reverse (a.left x h)) (reverse (a.right x h)),
    neg_num b.hΔ (a.left x h),mul_comm i]
  rfl

theorem key (a : Axis b) (i j : ℤ) : idx a (pt a i j) = i ∧ col a (pt a i j) = j :=
  ⟨first_point b.hΔ a.eq i j,second_point b.hΔ a.eq i j⟩

theorem unique (a : Axis b) (hx : x ∈ cols b) (hy : y ∈ cols b)
    (hi : idx a x = idx a y) (hj : col a x = col a y) : x = y :=
  (recover a hx).symm.trans (by rw [hi,hj,recover a hy])

end BPSW.GramStrip

#check @BPSW.GramStrip.mem
#check @BPSW.GramStrip.reverse
#check @BPSW.GramStrip.extend
#check @BPSW.GramStrip.recover
#check @BPSW.GramStrip.affine
#check @BPSW.GramStrip.key
#check @BPSW.GramStrip.unique
#print axioms BPSW.GramStrip.mem
#print axioms BPSW.GramStrip.reverse
#print axioms BPSW.GramStrip.extend
#print axioms BPSW.GramStrip.recover
#print axioms BPSW.GramStrip.affine
#print axioms BPSW.GramStrip.key
#print axioms BPSW.GramStrip.unique
