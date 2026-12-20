import BPSW.NeutralSubsetEnergy
import Mathlib.GroupTheory.Index

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.NeutralSubsetPrune

open NeutralSubsetEnergy (characterEnergy character_product_norm_le_energy)

variable {ι G : Type*} [CommGroup G] [Fintype G]

/-- The neutral-subset criterion in the ambient group allows characters
that take the value one on every selected label. -/
theorem exists_neutral_subset_of_trivial_or_energy (S : Finset ι) (g : ι → G)
    (hEnergy : ∀ χ : AddChar (Additive G) ℂ,
      (∀ i ∈ S, χ (Additive.ofMul (g i)) = 1) ∨
        4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ)
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  by_contra hNo
  have hFilter : (S.powerset.filter fun J => (∏ i ∈ J, g i) = 1) = {∅} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro hJ
      by_contra hj
      exact hNo ⟨J, hJ.1, Finset.nonempty_iff_ne_empty.mpr hj, hJ.2⟩
    · rintro rfl
      simp
  let m : ℝ := Fintype.card G
  let c : ℝ := 2 ^ S.card
  let f (χ : AddChar (Additive G) ℂ) := ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))
  let U := Finset.univ.erase (1 : AddChar (Additive G) ℂ)
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hc : 0 < c := by dsimp [c]; positivity
  have h2m : 0 < 2 * m := by positivity
  have hSum : (∑ χ, f χ) = (Fintype.card G : ℂ) := by
    change (∑ χ : AddChar (Additive G) ℂ, ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))) = _
    rw [NeutralSubsetFourier.sum_character_products_eq_neutral_count, hFilter,
      Finset.card_singleton, Nat.cast_one, one_mul]
  have hReSum : (∑ χ, (f χ).re) = m := calc
    _ = (∑ χ, f χ).re := (map_sum Complex.reAddGroupHom f Finset.univ).symm
    _ = m := by rw [hSum]; exact Complex.natCast_re _
  have hTrivial (χ : AddChar (Additive G) ℂ)
      (hχ : ∀ i ∈ S, χ (Additive.ofMul (g i)) = 1) : (f χ).re = c := by
    have hProd : f χ = ((c : ℝ) : ℂ) := by
      calc
        f χ = ∏ _i ∈ S, (2 : ℂ) := Finset.prod_congr rfl (fun i hi => by rw [hχ i hi]; norm_num)
        _ = _ := by simp [c, Complex.ofReal_pow]
    rw [hProd, Complex.ofReal_re]
  have hCount : (U.card : ℝ) ≤ m := by
    have hh := Finset.card_le_card (Finset.erase_subset
      (1 : AddChar (Additive G) ℂ) Finset.univ)
    rw [Finset.card_univ, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change ((Finset.univ.erase (1 : AddChar (Additive G) ℂ)).card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hTerm (χ : AddChar (Additive G) ℂ) : -(c / (2 * m)) ≤ (f χ).re := by
    rcases hEnergy χ with hχ | hχ
    · rw [hTrivial χ hχ]
      have hNonneg : 0 ≤ c / (2 * m) := (div_pos hc h2m).le
      linarith only [hc, hNonneg]
    · change 4 * Real.log (2 * m) ≤ characterEnergy S g χ at hχ
      have hExp : Real.exp (-characterEnergy S g χ / 4) ≤ Real.exp (-Real.log (2 * m)) :=
        Real.exp_le_exp.mpr (by linarith only [hχ])
      rw [Real.exp_neg, Real.exp_log h2m] at hExp
      have hNorm : ‖f χ‖ ≤ c / (2 * m) :=
        (character_product_norm_le_energy S g χ).trans
          (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hExp hc.le)
      exact (neg_le_neg hNorm).trans (by linarith only [neg_le_abs (f χ).re, Complex.abs_re_le_norm (f χ)])
  have hRest : -(c / 2) ≤ ∑ χ ∈ U, (f χ).re := calc
    _ = m * (-(c / (2 * m))) := by field_simp
    _ ≤ (U.card : ℝ) * (-(c / (2 * m))) :=
      mul_le_mul_of_nonpos_right hCount (neg_nonpos.mpr (div_pos hc h2m).le)
    _ = ∑ _χ ∈ U, -(c / (2 * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun χ _ => hTerm χ)
  have hSplit := Finset.add_sum_erase Finset.univ (fun χ => (f χ).re)
    (Finset.mem_univ (1 : AddChar (Additive G) ℂ))
  rw [hReSum] at hSplit
  change (f 1).re + (∑ χ ∈ U, (f χ).re) = m at hSplit
  rw [hTrivial 1 (fun _ _ => AddChar.one_apply _)] at hSplit
  change 2 * m < c at hSize
  linarith only [hSplit, hSize, hRest]

private def characterHom (χ : AddChar (Additive G) ℂ) : G →* ℂ where
  toFun x := χ (Additive.ofMul x)
  map_one' := χ.map_zero_eq_one
  map_mul' x y := χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

/-- Deleting the labels on which a character is not one costs at most its
support size. If this support is nonempty, the remaining labels lie in a
subgroup of at most half the size of the original carrier subgroup. -/
theorem exists_pruned_carrier (T : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) (H : Subgroup G) (B : ℕ)
    (hLabels : ∀ i ∈ T, g i ∈ H)
    (hActive : ∃ i ∈ T, χ (Additive.ofMul (g i)) ≠ 1)
    (hSupport : (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card ≤ B) :
    ∃ (T' : Finset ι) (H' : Subgroup G), T' ⊆ T ∧ H' ≤ H ∧
      T.card ≤ T'.card + B ∧ (∀ i ∈ T', g i ∈ H') ∧
      (∀ i ∈ T', χ (Additive.ofMul (g i)) = 1) ∧
      2 * Nat.card H' ≤ Nat.card H := by
  let T' := T.filter fun i => χ (Additive.ofMul (g i)) = 1
  let H' := H ⊓ (characterHom χ).ker
  have hSub : H' ≤ H := inf_le_left
  refine ⟨T', H', Finset.filter_subset _ _, hSub, ?_, ?_, ?_, ?_⟩
  · have hSplit := Finset.card_filter_add_card_filter_not
      (s := T) (p := fun i => χ (Additive.ofMul (g i)) = 1)
    change T'.card + (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card = T.card at hSplit
    omega
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact ⟨hLabels i hi'.1, hi'.2⟩
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · let K := H'.subgroupOf H
    obtain ⟨i, hi, hiχ⟩ := hActive
    have hProper : K ≠ ⊤ := by
      intro hTop
      have hiK : (⟨g i, hLabels i hi⟩ : H) ∈ K := by rw [hTop]; exact Subgroup.mem_top _
      exact hiχ hiK.2
    have hIndex : 2 ≤ K.index := K.one_lt_index_of_ne_top hProper
    have hCard : Nat.card K = Nat.card H' :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSub).toEquiv
    calc
      2 * Nat.card H' ≤ K.index * Nat.card K := by
        rw [← hCard]
        exact Nat.mul_le_mul_right _ hIndex
      _ = Nat.card H := K.index_mul_card

/-- At most one bounded deletion is needed for each factor of two in the
carrier size. The resulting labels meet the energy dichotomy in the same
ambient group. -/
theorem exists_subset_of_low_energy_support (S : Finset ι) (g : ι → G) (m k B : ℕ)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hSupport : ∀ T : Finset ι, T ⊆ S → m ≤ T.card →
      ∀ χ : AddChar (Additive G) ℂ,
        characterEnergy T g χ < 4 * Real.log (2 * (Fintype.card G : ℝ)) →
          (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card ≤ B) :
    ∃ T : Finset ι, T ⊆ S ∧ m ≤ T.card ∧
      ∀ χ : AddChar (Additive G) ℂ, (∀ i ∈ T, χ (Additive.ofMul (g i)) = 1) ∨
        4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy T g χ := by
  have hAux (j : ℕ) (T : Finset ι) (H : Subgroup G)
      (hTS : T ⊆ S) (hT : m + j * B ≤ T.card)
      (hH : Nat.card H < 2 ^ (j + 1)) (hLabels : ∀ i ∈ T, g i ∈ H) :
      ∃ V : Finset ι, V ⊆ T ∧ m ≤ V.card ∧
        ∀ χ : AddChar (Additive G) ℂ, (∀ i ∈ V, χ (Additive.ofMul (g i)) = 1) ∨
          4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy V g χ := by
    induction j generalizing T H with
    | zero =>
      have hmT : m ≤ T.card := by simpa only [zero_mul, add_zero] using hT
      letI : Fintype H := Fintype.ofFinite H
      have hSmall : Fintype.card H ≤ 1 := by
        rw [← Nat.card_eq_fintype_card]
        simp only [Nat.zero_add, pow_one] at hH
        omega
      refine ⟨T, Finset.Subset.rfl, hmT, fun χ => Or.inl (fun i hi => ?_)⟩
      have hEq : (⟨g i, hLabels i hi⟩ : H) = 1 := (Fintype.card_le_one_iff.mp hSmall) _ _
      have hGi : g i = 1 := congrArg Subtype.val hEq
      rw [hGi]
      exact χ.map_zero_eq_one
    | succ j ih =>
      have hmT : m ≤ T.card := (Nat.le_add_right _ _).trans hT
      by_cases hGood : ∀ χ : AddChar (Additive G) ℂ,
          (∀ i ∈ T, χ (Additive.ofMul (g i)) = 1) ∨
            4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy T g χ
      · exact ⟨T, Finset.Subset.rfl, hmT, hGood⟩
      · push Not at hGood
        obtain ⟨χ, hActive, hLow⟩ := hGood
        obtain ⟨T', H', hT'T, _, hLoss, hLabels', _, hHalf⟩ :=
          exists_pruned_carrier T g χ H B hLabels hActive (hSupport T hTS hmT χ hLow)
        have hSize' : m + j * B ≤ T'.card := by rw [Nat.succ_mul] at hT; omega
        have hH' : Nat.card H' < 2 ^ (j + 1) := by
          rw [pow_succ] at hH
          omega
        obtain ⟨V, hVT', hmV, hV⟩ := ih T' H' (hT'T.trans hTS) hSize' hH' hLabels'
        exact ⟨V, hVT'.trans hT'T, hmV, hV⟩
  have hTop : Nat.card (⊤ : Subgroup G) < 2 ^ (k + 1) := by
    rwa [Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv,
      Nat.card_eq_fintype_card]
  exact hAux k S ⊤ Finset.Subset.rfl hSize hTop (fun i _ => Subgroup.mem_top (g i))

/-- A bound on the number of labels affected by every low-energy character
on each candidate subset suffices for a nonempty neutral subset. -/
theorem exists_neutral_subset_of_low_energy_support (S : Finset ι) (g : ι → G) (m k B : ℕ)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hSupport : ∀ T : Finset ι, T ⊆ S → m ≤ T.card →
      ∀ χ : AddChar (Additive G) ℂ,
        characterEnergy T g χ < 4 * Real.log (2 * (Fintype.card G : ℝ)) →
          (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card ≤ B) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  obtain ⟨T, hTS, hmT, hEnergy⟩ := exists_subset_of_low_energy_support S g m k B hGroup hSize hSupport
  have hPow : (2 : ℕ) ^ m ≤ 2 ^ T.card := Nat.pow_le_pow_right (by decide) hmT
  have hSizeT : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ T.card := by
    exact_mod_cast hGrowth.trans_le hPow
  obtain ⟨J, hJT, hJ, hNeutral⟩ := exists_neutral_subset_of_trivial_or_energy T g hEnergy hSizeT
  exact ⟨J, hJT.trans hTS, hJ, hNeutral⟩

end BPSW.NeutralSubsetPrune

#check @BPSW.NeutralSubsetPrune.exists_neutral_subset_of_trivial_or_energy
#check @BPSW.NeutralSubsetPrune.exists_pruned_carrier
#check @BPSW.NeutralSubsetPrune.exists_subset_of_low_energy_support
#check @BPSW.NeutralSubsetPrune.exists_neutral_subset_of_low_energy_support
#print axioms BPSW.NeutralSubsetPrune.exists_neutral_subset_of_trivial_or_energy
#print axioms BPSW.NeutralSubsetPrune.exists_pruned_carrier
#print axioms BPSW.NeutralSubsetPrune.exists_subset_of_low_energy_support
#print axioms BPSW.NeutralSubsetPrune.exists_neutral_subset_of_low_energy_support
