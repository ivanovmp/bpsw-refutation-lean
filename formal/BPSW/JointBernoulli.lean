import BPSW.JointTargetFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.JointBernoulli

variable {ι G : Type*} [CommGroup G]

/-- The probability weight of one finite selection. -/
noncomputable def bernoulliWeight (S : Finset ι) (p : ι → ℝ) (J : Finset ι) : ℝ :=
  (∏ i ∈ J, p i) * (∏ i ∈ S \ J, (1 - p i))

/-- The Fourier coefficient of the product of independent selections. -/
noncomputable def bernoulliCoefficient (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℂ :=
  ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * χ (Additive.ofMul (b i)))

/-- The weighted sum of squared distances from the identity character value. -/
noncomputable def bernoulliEnergy (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℝ :=
  ∑ i ∈ S, p i * (1 - p i) * ‖1 - χ (Additive.ofMul (b i))‖ ^ 2

private theorem norm_bernoulli_factor_le (p : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 - (p : ℂ) + (p : ℂ) * z‖ ≤ Real.exp (-(p * (1 - p) * ‖1 - z‖ ^ 2) / 2) := by
  have hzSq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have hDist : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hMod : ‖1 - (p : ℂ) + (p : ℂ) * z‖ ^ 2 =
      (1 - p + p * z.re) ^ 2 + (p * z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hSq : ‖1 - (p : ℂ) + (p : ℂ) * z‖ ^ 2 = 1 - p * (1 - p) * ‖1 - z‖ ^ 2 := by
    rw [hDist, hMod]
    linear_combination p * hzSq
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [hSq, pow_two (Real.exp _), ← Real.exp_add, show
    -(p * (1 - p) * ‖1 - z‖ ^ 2) / 2 + -(p * (1 - p) * ‖1 - z‖ ^ 2) / 2 =
      -(p * (1 - p) * ‖1 - z‖ ^ 2) by ring]
  linarith only [Real.add_one_le_exp (-(p * (1 - p) * ‖1 - z‖ ^ 2))]

/-- The Fourier coefficient of independent selections is bounded by the
exponential of minus half the weighted squared-distance sum. -/
theorem norm_bernoulli_coefficient_le [Finite G] (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    ‖bernoulliCoefficient S p b χ‖ ≤ Real.exp (-(bernoulliEnergy S p b χ) / 2) := by
  rw [bernoulliCoefficient, norm_prod]
  calc
    _ ≤ ∏ i ∈ S, Real.exp (-(p i * (1 - p i) * ‖1 - χ (Additive.ofMul (b i))‖ ^ 2) / 2) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ =>
        norm_bernoulli_factor_le (p i) _ (χ.norm_apply _))
    _ = _ := by rw [← Real.exp_sum, bernoulliEnergy, ← Finset.sum_div, ← Finset.sum_neg_distrib]

private theorem character_prod (χ : AddChar (Additive G) ℂ) (b : ι → G) (J : Finset ι) :
    χ (Additive.ofMul (∏ i ∈ J, b i)) = ∏ i ∈ J, χ (Additive.ofMul (b i)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change χ (Additive.ofMul (b i) + Additive.ofMul (∏ r ∈ J, b r)) = _
    rw [AddChar.map_add_eq_mul, ih]

/-- Expanding the independent factors gives the sum over all subsets
with their individual probability weights. -/
theorem bernoulli_coefficient_eq_subset_sum (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    bernoulliCoefficient S p b χ =
      ∑ J ∈ S.powerset, (bernoulliWeight S p J : ℂ) *
        χ (Additive.ofMul (∏ i ∈ J, b i)) := by
  calc
    _ = ∏ i ∈ S, ((p i : ℂ) * χ (Additive.ofMul (b i)) + (1 - (p i : ℂ))) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    _ = ∑ J ∈ S.powerset, (∏ i ∈ J, (p i : ℂ) * χ (Additive.ofMul (b i))) *
        (∏ i ∈ S \ J, (1 - (p i : ℂ))) := Finset.prod_add _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      have hA : (∏ i ∈ J, (p i : ℂ)) = ((∏ i ∈ J, p i : ℝ) : ℂ) :=
        (map_prod Complex.ofRealHom p J).symm
      have hB : (∏ i ∈ S \ J, (1 - (p i : ℂ))) = ((∏ i ∈ S \ J, (1 - p i) : ℝ) : ℂ) := by
        have hh := (map_prod Complex.ofRealHom (fun i => 1 - p i) (S \ J)).symm
        change (∏ i ∈ S \ J, ((1 - p i : ℝ) : ℂ)) = ((∏ i ∈ S \ J, (1 - p i) : ℝ) : ℂ) at hh
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hh
      rw [Finset.prod_mul_distrib, hA, hB, ← character_prod, mul_right_comm, ← Complex.ofReal_mul]
      rfl

variable [Fintype G]

/-- The weighted character sum is the order of the group times the total
probability of selections attaining the target. -/
theorem bernoulli_target_fourier_eq_weight (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (target : G) :
    (∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ) =
      (Fintype.card G : ℂ) * ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, b i) = target),
        (bernoulliWeight S p J : ℂ) := by
  let f (χ : AddChar (Additive G) ℂ) (J : Finset ι) :=
    χ (Additive.ofMul (target⁻¹ * ∏ i ∈ J, b i))
  have hExpand (χ : AddChar (Additive G) ℂ) :
      χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ =
        ∑ J ∈ S.powerset, (bernoulliWeight S p J : ℂ) * f χ J := by
    rw [bernoulli_coefficient_eq_subset_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    change χ (Additive.ofMul target⁻¹) * ((bernoulliWeight S p J : ℂ) *
      χ (Additive.ofMul (∏ i ∈ J, b i))) =
        (bernoulliWeight S p J : ℂ) *
          χ (Additive.ofMul target⁻¹ + Additive.ofMul (∏ i ∈ J, b i))
    rw [AddChar.map_add_eq_mul, mul_left_comm]
  have hHit (J : Finset ι) :
      Additive.ofMul (target⁻¹ * ∏ i ∈ J, b i) = 0 ↔ (∏ i ∈ J, b i) = target := by
    change target⁻¹ * (∏ i ∈ J, b i) = 1 ↔ (∏ i ∈ J, b i) = target
    rw [inv_mul_eq_one, eq_comm]
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  calc
    (∑ J ∈ S.powerset, ∑ χ : AddChar (Additive G) ℂ, (bernoulliWeight S p J : ℂ) * f χ J) =
        ∑ J ∈ S.powerset, if (∏ i ∈ J, b i) = target then
          (Fintype.card G : ℂ) * (bernoulliWeight S p J : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      rw [← Finset.mul_sum]
      simp only [f, AddChar.sum_apply_eq_ite, hHit,
        Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
      split_ifs
      · exact mul_comm _ _
      · exact mul_zero _
    _ = _ := by rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- If no nonempty selection hits the target, a large partial Fourier sum
forces a character outside that partial sum with energy below E. -/
theorem exists_low_energy_character_of_missing_nonempty_target
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (target : G)
    (Low : Finset (AddChar (Additive G) ℂ)) (E : ℝ)
    (hProb : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (hMissing : ¬ ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, b i) = target)
    (hPartial : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      ‖∑ χ ∈ Low, χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ‖) :
    ∃ χ : AddChar (Additive G) ℂ, χ ∉ Low ∧ bernoulliEnergy S p b χ < E := by
  let m : ℝ := Fintype.card G
  let w : ℝ := ∏ i ∈ S, (1 - p i)
  let A := S.powerset.filter (fun J => (∏ i ∈ J, b i) = target)
  let f (χ : AddChar (Additive G) ℂ) :=
    χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ
  have hA : A ⊆ {∅} := by
    intro J hj
    obtain ⟨hSub, hh⟩ := Finset.mem_filter.mp hj
    by_contra hBad
    have hNe := Finset.nonempty_iff_ne_empty.mpr (fun h => hBad (Finset.mem_singleton.mpr h))
    exact hMissing ⟨J, Finset.mem_powerset.mp hSub, hNe, hh⟩
  have hw : 0 ≤ w := Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hProb i hi).2)
  have hFull : ‖∑ χ, f χ‖ ≤ m * w := calc
    _ = m * ‖∑ J ∈ A, (bernoulliWeight S p J : ℂ)‖ := by
      rw [show (∑ χ, f χ) = (Fintype.card G : ℂ) * ∑ J ∈ A, (bernoulliWeight S p J : ℂ) from
        bernoulli_target_fourier_eq_weight S p b target, norm_mul, Complex.norm_natCast]
    _ ≤ m * ∑ J ∈ A, ‖(bernoulliWeight S p J : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ m * ∑ J ∈ ({∅} : Finset (Finset ι)), ‖(bernoulliWeight S p J : ℂ)‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [Finset.sum_singleton, show bernoulliWeight S p ∅ = w by simp [bernoulliWeight, w],
        Complex.norm_real, Real.norm_of_nonneg hw]
  by_contra hNone
  push Not at hNone
  have hTerm (χ : AddChar (Additive G) ℂ) (hχ : χ ∈ Lowᶜ) : ‖f χ‖ ≤ Real.exp (-E / 2) := by
    have he := hNone χ (Finset.mem_compl.mp hχ)
    have hExp : Real.exp (-(bernoulliEnergy S p b χ) / 2) ≤ Real.exp (-E / 2) :=
      Real.exp_le_exp.mpr (by linarith only [he])
    unfold f
    rw [norm_mul, χ.norm_apply, one_mul]
    exact (norm_bernoulli_coefficient_le S p b χ).trans hExp
  have hCard : (Lowᶜ.card : ℝ) ≤ m := by
    have hh := Finset.card_le_univ Lowᶜ
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change (Lowᶜ.card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hHigh : ‖∑ χ ∈ Lowᶜ, f χ‖ ≤ m * Real.exp (-E / 2) := calc
    _ ≤ ∑ χ ∈ Lowᶜ, ‖f χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ Lowᶜ, Real.exp (-E / 2) := Finset.sum_le_sum hTerm
    _ = (Lowᶜ.card : ℝ) * Real.exp (-E / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
  have hDisjoint : Disjoint Low Lowᶜ := Finset.disjoint_left.mpr
    (fun χ hχ hNot => (Finset.mem_compl.mp hNot) hχ)
  have hSplit : (∑ χ ∈ Low, f χ) + (∑ χ ∈ Lowᶜ, f χ) = ∑ χ, f χ := by
    rw [← Finset.sum_union hDisjoint, Finset.union_compl]
  have hLow : ‖∑ χ ∈ Low, f χ‖ ≤ m * w + m * Real.exp (-E / 2) := by
    rw [eq_sub_of_add_eq hSplit]
    exact (norm_sub_le _ _).trans (add_le_add hFull hHigh)
  rw [← mul_add] at hLow
  exact (not_lt_of_ge hLow) hPartial

end BPSW.JointBernoulli

#check @BPSW.JointBernoulli.norm_bernoulli_coefficient_le
#check @BPSW.JointBernoulli.bernoulli_coefficient_eq_subset_sum
#check @BPSW.JointBernoulli.bernoulli_target_fourier_eq_weight
#check @BPSW.JointBernoulli.exists_low_energy_character_of_missing_nonempty_target
#print axioms BPSW.JointBernoulli.norm_bernoulli_coefficient_le
#print axioms BPSW.JointBernoulli.bernoulli_coefficient_eq_subset_sum
#print axioms BPSW.JointBernoulli.bernoulli_target_fourier_eq_weight
#print axioms BPSW.JointBernoulli.exists_low_energy_character_of_missing_nonempty_target
