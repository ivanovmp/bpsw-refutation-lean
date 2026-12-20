import BPSW.ArcSums
import BPSW.ArcLift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcBox


open BPSW.ArcGate BPSW.ArcSums BPSW.ArcNodes

abbrev Triple := ℕ × ℕ × ℕ

def box (A S T : Finset ℕ) := A ×ˢ (S ×ˢ T)
def base (x : Triple) := x.2.1 * x.2.2
def num (x : Triple) := x.1 * base x
def val (x : Triple) : ℤ := (num x:ℤ) - x.1
noncomputable def wt (D B : ℕ → ℝ) (x : Triple) : ℂ := ↑(D x.2.1 * B x.2.2)

variable {G : ℕ} [NeZero G]

noncomputable def node (Y : ℕ) (E : Finset Triple) (D B : ℕ → ℝ) (j : ZMod G) : ℂ :=
  ∑ x ∈ E, ∑ y ∈ E, if |(num x:ℤ) - num y| ≤ (Y:ℤ) then
    ZMod.stdAddChar (j * ((val x - val y:ℤ) : ZMod G)) * (wt D B x * wt D B y) else 0

theorem swap (A S T : Finset ℕ) (f : Triple → Triple → ℂ) :
    (∑ p ∈ A ×ˢ A, ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
      f (p.2,u,v) (p.1,r,s)) = ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y := by
  simp only [box,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]

theorem grid (A S T : Finset ℕ) (Y : ℕ) (D B : ℕ → ℝ) (U : Finset (ZMod G)) :
    total U Y (A ×ˢ A) S T D B = (∑ j ∈ U, node Y (box A S T) D B j) / (G:ℂ) := by
  let f (x y : Triple) (j : ZMod G) :=
    if |(num x:ℤ) - num y| ≤ (Y:ℤ) then
      ZMod.stdAddChar (j * ((val x - val y:ℤ) : ZMod G)) * (wt D B x * wt D B y) else 0
  change _ = (∑ j ∈ U, ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y j) / (G:ℂ)
  have he : (∑ j ∈ U, ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y j) =
      ∑ x ∈ box A S T, ∑ y ∈ box A S T, ∑ j ∈ U, f x y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he,← swap A S T (fun x y => ∑ j ∈ U, f x y j)]
  simp only [total,ArcSplit.value,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hp : phase p.1 p.2 (u*v) (r*s) = val (p.2,u,v) - val (p.1,r,s) := by
    simp only [phase,t,val,num,base,Nat.cast_mul]
    ring
  simp only [ArcSplit.entry, hp, t, f, num, base, Nat.cast_mul, wt, Complex.ofReal_mul]
  split
  · simp only [ArcOrtho.kernel,div_mul_eq_mul_div,Finset.sum_mul,Finset.sum_div]
  · simp

theorem rational {Q Z Y : ℕ} (hfac : Q.factorial ∣ G) (hcut : 4*Q^2*Z < Y)
    (A S T : Finset ℕ) (D B : ℕ → ℝ) :
    total (major Q Z Y G) Y (A ×ˢ A) S T D B =
    (∑ z ∈ centers Q, ∑ r ∈ offsets (width G Z Y),
      node Y (box A S T) D B (ArcLift.addr G (z,r))) / (G:ℂ) := by
  rw [grid]
  change (∑ j ∈ (centers Q ×ˢ offsets (width G Z Y)).image (ArcLift.addr G), node Y (box A S T) D B j) / (G:ℂ) = _
  rw [Finset.sum_image (ArcLift.injOn (NeZero.pos G) hfac hcut), Finset.sum_product]

end BPSW.ArcBox

#check @BPSW.ArcBox.swap
#check @BPSW.ArcBox.grid
#check @BPSW.ArcBox.rational
#print axioms BPSW.ArcBox.swap
#print axioms BPSW.ArcBox.grid
#print axioms BPSW.ArcBox.rational
