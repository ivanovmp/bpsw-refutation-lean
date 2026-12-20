import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option Elab.async false
open scoped BigOperators

namespace BPSW.PoolHarmonic

theorem bound {S : Finset ℕ} {X : ℕ} {a h : ℝ} (hx : 0 < X)
    (hs : ∀ r ∈ S, 0 < r ∧ r ≤ X) (ha : 0 ≤ a) (hh : 1 + Real.log X ≤ h) :
    (∑ r ∈ S, (a/h^2)/(r : ℝ)) ≤ a/h := by
  have hLog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X from hx))
  have hPos : 0 < h := by linarith
  have hSub : S ⊆ Finset.Icc 1 X := fun r hr =>
    Finset.mem_Icc.mpr ⟨(hs r hr).1, (hs r hr).2⟩
  have hHarmonic : (∑ r ∈ S, (r : ℝ)⁻¹) ≤ h := by
    calc
      _ ≤ ∑ r ∈ Finset.Icc 1 X, (r : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = (harmonic X : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log X := harmonic_le_one_add_log X
      _ ≤ h := hh
  calc
    _ = (a/h^2) * ∑ r ∈ S, (r : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ (a/h^2)*h := mul_le_mul_of_nonneg_left hHarmonic (div_nonneg ha (sq_nonneg _))
    _ = _ := by field_simp

end BPSW.PoolHarmonic

#check @BPSW.PoolHarmonic.bound
#print axioms BPSW.PoolHarmonic.bound
