import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.NeutralSubsetFourier

variable {ι G : Type*} [CommGroup G]

private theorem character_prod (χ : AddChar (Additive G) ℂ) (g : ι → G) (T : Finset ι) :
    χ (Additive.ofMul (∏ i ∈ T, g i)) = ∏ i ∈ T, χ (Additive.ofMul (g i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    change χ (Additive.ofMul (g a) + Additive.ofMul (∏ i ∈ T, g i)) = _
    rw [AddChar.map_add_eq_mul, ih]

variable [Fintype G]

/-- Summing the character products counts all neutral subsets, including
the empty subset, each with weight the order of the group. -/
theorem sum_character_products_eq_neutral_count (S : Finset ι) (g : ι → G) :
    (∑ χ : AddChar (Additive G) ℂ, ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))) =
      ((S.powerset.filter fun J => (∏ i ∈ J, g i) = 1).card : ℂ) * (Fintype.card G : ℂ) := by
  simp_rw [Finset.prod_one_add, ← character_prod]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  change (∑ J ∈ S.powerset, if (∏ i ∈ J, g i) = 1 then
    (Fintype.card (Additive G) : ℂ) else 0) = _
  rw [Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- A strict bound on the nontrivial character contributions forces a
neutral subset other than the empty one. -/
theorem exists_nonempty_neutral_subset_of_fourier (S : Finset ι) (g : ι → G)
    (hBound :
      (∑ χ ∈ Finset.univ.erase (1 : AddChar (Additive G) ℂ),
        ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + (Fintype.card G : ℝ) <
        (2 : ℝ) ^ S.card) :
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
  let f (χ : AddChar (Additive G) ℂ) := ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))
  have hSum : (∑ χ, f χ) = (Fintype.card G : ℂ) := by
    change (∑ χ : AddChar (Additive G) ℂ, ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))) = _
    rw [sum_character_products_eq_neutral_count, hFilter, Finset.card_singleton,
      Nat.cast_one, one_mul]
  have hOne : f 1 = (2 : ℂ) ^ S.card := by
    simp only [f, AddChar.one_apply, one_add_one_eq_two, Finset.prod_const]
  have hSplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (1 : AddChar (Additive G) ℂ))
  rw [hSum] at hSplit
  have hRest := eq_sub_of_add_eq hSplit
  have hLower : (2 : ℝ) ^ S.card ≤
      (Fintype.card G : ℝ) + ∑ χ ∈ Finset.univ.erase 1, ‖f χ‖ := calc
    (2 : ℝ) ^ S.card = ‖f 1‖ := by rw [hOne, norm_pow, Complex.norm_two]
    _ = ‖(Fintype.card G : ℂ) - ∑ χ ∈ Finset.univ.erase 1, f χ‖ := congrArg norm hRest
    _ ≤ (Fintype.card G : ℝ) + ‖∑ χ ∈ Finset.univ.erase 1, f χ‖ := by
      simpa only [Complex.norm_natCast] using
        norm_sub_le (Fintype.card G : ℂ) (∑ χ ∈ Finset.univ.erase 1, f χ)
    _ ≤ _ := add_le_add (le_refl _) (norm_sum_le _ _)
  exact (not_lt_of_ge (by simpa only [add_comm] using hLower)) hBound

end BPSW.NeutralSubsetFourier

#check @BPSW.NeutralSubsetFourier.sum_character_products_eq_neutral_count
#check @BPSW.NeutralSubsetFourier.exists_nonempty_neutral_subset_of_fourier
#print axioms BPSW.NeutralSubsetFourier.sum_character_products_eq_neutral_count
#print axioms BPSW.NeutralSubsetFourier.exists_nonempty_neutral_subset_of_fourier
