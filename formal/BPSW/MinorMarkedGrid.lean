import BPSW.MinorCenter
import BPSW.MinorEdgeSpacing

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorMarkedGrid


open BPSW.MinorPower BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing


variable {d : Data} {t : Point} {x y z : Site d}

def s (d : Data) : ℕ := 2*res d
def k (t : Point) : ℕ := 2*t.2.2+1

theorem completion (d : Data) (t : Point) :
    ∃ u c : ℤ, u*(k t:ℤ)-(s d:ℤ)*c = 1 := by
  apply (MinorBezout.coprime_iff _ _).mp
  have hh : Nat.Coprime 2 (k t) := Nat.coprime_two_left.mpr ⟨_,rfl⟩
  exact Nat.coprime_mul_iff_left.mpr ⟨hh,hh.pow_left _⟩

theorem lower (ht : t ∈ grid (res d)) (hx : x ∈ space d t) :
    (↑(2^n d.b:ℕ):ℤ) < dot (s d) (k t) x.2 := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have hy := (MinorAxis.edge (MinorCenter.pos d) _).mp
    (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
  rw [← MinorCenter.center_eq (MinorCenter.pos d)] at hy
  have hl := MinorCenter.lower (zero_lt_one.trans hy.1).le hy.2 (short hx).1
  have hh : ((2^n d.b:ℕ):ℝ) < (dot (s d) (k t) x.2:ℝ) := by
    rw [MinorCenter.dot_eq _ hs]
    have h1 : ((2^n d.b:ℕ):ℝ) < res d := by exact_mod_cast MinorRes.threshold d
    have h2 : 2*(res d:ℝ) ≤ s d := by unfold s; push_cast; exact le_rfl
    change 1/2 ≤ tau x.2 ((k t:ℝ)/(s d:ℝ)) at hl
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (s d))]
  exact_mod_cast hh

theorem small (hx : x ∈ space d t) (hy : y ∈ space d t) (hz : z ∈ space d t) :
    |dot (s d) (k t) y.2-dot (s d) (k t) z.2| ≤ dot (s d) (k t) x.2 := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have ha : 0 < scaleY d t := by
    unfold scaleY center
    have hr := MinorCenter.pos d
    positivity
  have hm : |height d t y.2-height d t z.2| ≤ height d t x.2 := by
    obtain ⟨h1,h2⟩ := short hy
    obtain ⟨h3,h4⟩ := short hz
    have h5 := (short hx).1
    exact abs_le.mpr ⟨by linarith only [h5,h1,h4],by linarith only [h5,h3,h2]⟩
  unfold height L at hm
  rw [← mul_sub,abs_mul,abs_of_pos ha] at hm
  have hh := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hm ha)
    (Nat.cast_nonneg (s d) (α:=ℝ))
 
  have h : |(dot (s d) (k t) y.2:ℝ)-(dot (s d) (k t) z.2:ℝ)| ≤
      (dot (s d) (k t) x.2:ℝ) := by
    rw [MinorCenter.dot_eq _ hs,MinorCenter.dot_eq _ hs,MinorCenter.dot_eq _ hs]
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hh
  exact_mod_cast h

end BPSW.MinorMarkedGrid

#check @BPSW.MinorMarkedGrid.completion
#check @BPSW.MinorMarkedGrid.lower
#check @BPSW.MinorMarkedGrid.small
#print axioms BPSW.MinorMarkedGrid.completion
#print axioms BPSW.MinorMarkedGrid.lower
#print axioms BPSW.MinorMarkedGrid.small
