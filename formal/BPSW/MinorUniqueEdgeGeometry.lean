import BPSW.MinorCompanion

set_option Elab.async false

namespace BPSW.MinorUniqueEdgeGeometry

open MinorLine (Vec det)
open MinorCompanion (tau)
open MinorFrame (primitive)

/-- Integral coordinates in any determinant-one frame. -/
theorem decompose {z w : Vec} (hw : det z w = 1) (v : Vec) :
    v = (det v w*z.1+det z v*w.1, det v w*z.2+det z v*w.2) := by
  apply Prod.ext
  · dsimp only [det] at hw ⊢
    linear_combination -v.1*hw
  · dsimp only [det] at hw ⊢
    linear_combination -v.2*hw

theorem same_det {z x y : Vec} (hz : primitive z) (h : det z x = det z y) :
    ∃ k : ℤ, y = (x.1+k*z.1, x.2+k*z.2) := by
  obtain ⟨w, hw, _⟩ := MinorCompanion.exists_companion z hz
  have hx := decompose hw x
  have hy := decompose hw y
  rw [← h] at hy
  refine ⟨det y w-det x w, Prod.ext ?_ ?_⟩
  · have he₁ := congrArg Prod.fst hx
    have he₂ := congrArg Prod.fst hy
    dsimp only at he₁ he₂ ⊢
    linear_combination he₂-he₁
  · have he₁ := congrArg Prod.snd hx
    have he₂ := congrArg Prod.snd hy
    dsimp only at he₁ he₂ ⊢
    linear_combination he₂-he₁

/-- A determinant fibre has at most one position in the common half-open
short interval when a primitive source step has short coordinate above one. -/
theorem short_unique {z x y : Vec} {σ r : ℝ} (hz : primitive z)
    (hzL : 1 < σ*tau z r) (hxL : 1 < σ*tau x r) (hxU : σ*tau x r ≤ 2)
    (hyL : 1 < σ*tau y r) (hyU : σ*tau y r ≤ 2)
    (h : det z x = det z y) : x = y := by
  obtain ⟨k, hk⟩ := same_det hz h
  have he : σ*tau y r - σ*tau x r = (k:ℝ)*(σ*tau z r) := by
    rw [hk]
    simp only [tau, Int.cast_add, Int.cast_mul]
    ring
  have hz₀ : 0 ≤ σ*tau z r := (zero_lt_one.trans hzL).le
  have hk₀ : k = 0 := by
    rcases lt_trichotomy k 0 with hneg | hzero | hpos
    · have hkn : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hm := mul_le_mul_of_nonneg_right hkn hz₀
      exfalso
      linarith only [hm, he, hyL, hxU, hzL]
    · exact hzero
    · have hkp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hm := mul_le_mul_of_nonneg_right hkp hz₀
      exfalso
      linarith only [hm, he, hxL, hyU, hzL]
  simpa only [hk₀, zero_mul, add_zero] using hk.symm

end BPSW.MinorUniqueEdgeGeometry

#check @BPSW.MinorUniqueEdgeGeometry.decompose
#check @BPSW.MinorUniqueEdgeGeometry.same_det
#check @BPSW.MinorUniqueEdgeGeometry.short_unique
#print axioms BPSW.MinorUniqueEdgeGeometry.decompose
#print axioms BPSW.MinorUniqueEdgeGeometry.same_det
#print axioms BPSW.MinorUniqueEdgeGeometry.short_unique
