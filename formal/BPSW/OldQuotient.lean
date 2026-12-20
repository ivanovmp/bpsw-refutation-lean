import BPSW.JointBernoulli
import Mathlib.Algebra.Group.TypeTags.Hom

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldQuotient

open JointBernoulli

variable {ι G D : Type*} [CommGroup G] [CommGroup D]

noncomputable def pull (π : G →* D) (ψ : AddChar (Additive D) ℂ) :
    AddChar (Additive G) ℂ := ψ.compAddMonoidHom π.toAdditive

private theorem pull_injective (π : G →* D) (hπ : Function.Surjective π) :
    Function.Injective (pull π) := by
  apply AddChar.compAddMonoidHom_injective_left
  intro y
  obtain ⟨x, hx⟩ := hπ y.toMul
  exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩

/-- Triviality on the kernel is enough to reconstruct a quotient character. -/
theorem exists_pull (π : G →* D) (hπ : Function.Surjective π)
    (χ : AddChar (Additive G) ℂ)
    (h : ∀ x : G, π x = 1 → χ (Additive.ofMul x) = 1) :
    ∃ ψ : AddChar (Additive D) ℂ, pull π ψ = χ := by
  choose f hf using hπ
  have he (x y : G) (heq : π x = π y) :
      χ (Additive.ofMul x) = χ (Additive.ofMul y) := by
    have hz := h (x * y⁻¹) (by rw [map_mul, map_inv, heq, mul_inv_cancel])
    have hv := χ.map_add_eq_mul (Additive.ofMul (x * y⁻¹)) (Additive.ofMul y)
    rw [hz, one_mul] at hv
    change χ (Additive.ofMul (x * y⁻¹ * y)) = _ at hv
    rwa [inv_mul_cancel_right] at hv
  let ψ : AddChar (Additive D) ℂ :=
    { toFun := fun y => χ (Additive.ofMul (f y.toMul))
      map_zero_eq_one' := h _ (hf 1)
      map_add_eq_mul' := by
        intro y z
        refine (he (f (y.toMul * z.toMul)) (f y.toMul * f z.toMul) ?_).trans
          (χ.map_add_eq_mul (Additive.ofMul (f y.toMul)) (Additive.ofMul (f z.toMul)))
        rw [hf, map_mul, hf, hf] }
  refine ⟨ψ, ?_⟩
  apply DFunLike.ext
  intro x
  exact he (f (π x.toMul)) x.toMul (hf _)

variable [Fintype D]

/-- Pullbacks give the entire Fourier sum for the projected target. -/
theorem projected_sum (π : G →* D) (hπ : Function.Surjective π)
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (y : G) :
    (∑ χ ∈ Finset.univ.image (pull π),
      χ (Additive.ofMul y⁻¹) * bernoulliCoefficient S p b χ) =
    (Fintype.card D : ℂ) *
      ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, π (b i)) = π y),
        (bernoulliWeight S p J : ℂ) := by
  rw [Finset.sum_image (pull_injective π hπ).injOn,
    ← bernoulli_target_fourier_eq_weight S p (fun i => π (b i)) (π y)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  change ψ (Additive.ofMul (π y⁻¹)) * _ = _
  rw [map_inv]
  rfl

variable [Fintype G]

/-- A missing nonempty product with enough projected mass forces a
near character that is nontrivial on a specific element of the kernel. -/
theorem obstruction (π : G →* D) (hπ : Function.Surjective π)
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (y : G) (E : ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (hmiss : ¬ ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, b i) = y)
    (hgap : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      (Fintype.card D : ℝ) *
        ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, π (b i)) = π y),
          bernoulliWeight S p J) :
    ∃ χ : AddChar (Additive G) ℂ, bernoulliEnergy S p b χ < E ∧
      ∃ x : G, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1 := by
  have hpart : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      ‖∑ χ ∈ Finset.univ.image (pull π),
        χ (Additive.ofMul y⁻¹) * bernoulliCoefficient S p b χ‖ := by
    rw [projected_sum π hπ, norm_mul, Complex.norm_natCast, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs]
    exact hgap.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  obtain ⟨χ, hχ, hE⟩ :=
    exists_low_energy_character_of_missing_nonempty_target S p b y _ E hp hmiss hpart
  refine ⟨χ, hE, ?_⟩
  by_contra! h
  obtain ⟨ψ, hψ⟩ := exists_pull π hπ χ h
  exact hχ (Finset.mem_image.mpr ⟨ψ, Finset.mem_univ _, hψ⟩)

end BPSW.OldQuotient
#check @BPSW.OldQuotient.exists_pull
#print axioms BPSW.OldQuotient.exists_pull
#check @BPSW.OldQuotient.projected_sum
#print axioms BPSW.OldQuotient.projected_sum
#check @BPSW.OldQuotient.obstruction
#print axioms BPSW.OldQuotient.obstruction
