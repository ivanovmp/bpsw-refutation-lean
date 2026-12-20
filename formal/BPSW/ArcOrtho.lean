import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.ArcOrtho

variable {G : ℕ} [NeZero G]

noncomputable def kernel (U : Finset (ZMod G)) (p : ZMod G) : ℂ :=
  (∑ j ∈ U, ZMod.stdAddChar (j*p)) / (G:ℂ)

theorem norm_char (q : ZMod G) : ‖ZMod.stdAddChar q‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle q).norm_coe

theorem full (p : ZMod G) :
    kernel Finset.univ p = if p = 0 then 1 else 0 := by
  have hs : (∑ j : ZMod G, ZMod.stdAddChar (j*p)) = if p = 0 then (G:ℂ) else 0 := by
    simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
      AddChar.sum_mulShift p (ZMod.isPrimitive_stdAddChar G)
  have hG : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  unfold kernel
  rw [hs]
  by_cases hp : p = 0
  · simp only [if_pos hp, div_self hG]
  · simp only [if_neg hp, zero_div]

theorem norm_bound (U : Finset (ZMod G)) (p : ZMod G) :
    ‖kernel U p‖ ≤ (U.card : ℝ) / (G : ℝ) := by
  rw [kernel, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg G)
  calc
    _ ≤ ∑ j ∈ U, ‖ZMod.stdAddChar (j*p)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_char, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem split (U : Finset (ZMod G)) (p : ZMod G) :
    kernel U p + kernel (Finset.univ \ U) p = if p = 0 then 1 else 0 := by
  rw [← full p]
  unfold kernel
  rw [← add_div, add_comm, Finset.sum_sdiff (Finset.subset_univ U)]

end BPSW.ArcOrtho

#check @BPSW.ArcOrtho.norm_char
#check @BPSW.ArcOrtho.full
#check @BPSW.ArcOrtho.norm_bound
#check @BPSW.ArcOrtho.split
#print axioms BPSW.ArcOrtho.norm_char
#print axioms BPSW.ArcOrtho.full
#print axioms BPSW.ArcOrtho.norm_bound
#print axioms BPSW.ArcOrtho.split
