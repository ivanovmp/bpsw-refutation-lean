import BPSW.SieveRisk

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical

namespace BPSW.SieveFourier

variable {ι V : Type*} [CommGroup V] [Fintype V]
abbrev Dual (V : Type*) [CommGroup V] := AddChar (Additive V) ℂ

noncomputable def target (C : Finset V) (χ : Dual V) :=
  ∑ y ∈ C, χ (Additive.ofMul y⁻¹)

noncomputable def raw (T : Finset ι) (w : ι → ℝ) (b : ι → V) (χ : Dual V) :=
  ∑ i ∈ T, (w i : ℂ) * χ (Additive.ofMul (b i))

noncomputable def count (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :=
  ∑ i ∈ T, if b i ∈ C then w i else 0

theorem point (C : Finset V) (x : V) :
    (∑ χ : Dual V, target C χ * χ (Additive.ofMul x)) =
    if x ∈ C then (Fintype.card V : ℂ) else 0 := by
  have he (y : V) : Additive.ofMul y⁻¹ + Additive.ofMul x = 0 ↔ y = x := by
    change y⁻¹ * x = 1 ↔ y = x
    rw [inv_mul_eq_one]
  simp only [target,Finset.sum_mul,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [AddChar.sum_apply_eq_ite,he,Fintype.card_congr (Additive.ofMul : V ≃ Additive V).symm]
  simp

theorem inversion (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :
    (∑ χ : Dual V, target C χ * raw T w b χ) =
    (Fintype.card V : ℂ) * (count T w b C : ℂ) := by
  simp only [raw,Finset.mul_sum]
  rw [Finset.sum_comm,count,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (target C _) (w i : ℂ),← Finset.mul_sum,point]
  by_cases h : b i ∈ C <;> simp [h,mul_comm]

theorem difference (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :
    (∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, target C χ * raw T w b χ) =
    ((Fintype.card V * count T w b C - C.card * (∑ i ∈ T, w i) : ℝ) : ℂ) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),inversion]
  simp [target,raw,Complex.ofReal_sum]

theorem discrepancy (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V)
    (u : Dual V → ℝ) (hu : ∀ χ, χ ≠ 1 → 0 ≤ u χ)
    (h : ∀ χ, χ ≠ 1 → target C χ ≠ 0 → ‖raw T w b χ‖ ≤ u χ) :
    |(Fintype.card V : ℝ) * count T w b C - C.card * (∑ i ∈ T, w i)| ≤
      C.card * ∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, u χ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← difference,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
  have hn := (Finset.mem_erase.mp hχ).1
  by_cases he : target C χ = 0
  · rw [he,zero_mul,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hu χ hn)
  have hc : ‖target C χ‖ ≤ C.card := by
    refine (norm_sum_le _ _).trans ?_
    simp [AddChar.norm_apply]
  rw [norm_mul]
  exact mul_le_mul hc (h χ hn he) (norm_nonneg _) (Nat.cast_nonneg _)

end BPSW.SieveFourier

#check @BPSW.SieveFourier.point
#check @BPSW.SieveFourier.inversion
#check @BPSW.SieveFourier.difference
#check @BPSW.SieveFourier.discrepancy
#print axioms BPSW.SieveFourier.point
#print axioms BPSW.SieveFourier.inversion
#print axioms BPSW.SieveFourier.difference
#print axioms BPSW.SieveFourier.discrepancy
