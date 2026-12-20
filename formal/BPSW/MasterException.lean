import BPSW.MasterPacking
import BPSW.MasterUpper

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterException

open MasterEnergy MasterUpper

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At least one modulus in T fails the lower count forced by
the availability of records when the bounds are strictly separated. -/
theorem exists_sparse (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (b' : ∀ W : ↥S, ι → (ZMod W.val)ˣ)
    (hb' : ∀ W : ↥S, ∀ i, ((b' W i : (ZMod W.val)ˣ) : ZMod W.val) = (b i : ZMod W.val))
    {X z j L n d R : ℕ} {H : ℝ} (h : MomentData S b w X z j L H)
    (T : Finset ↥S)
    (hgap : (R : ℝ) * ((2 : ℝ) ^ (2 * j) * ((∑ W ∈ S, w W * (W.totient : ℝ)) *
      (j.factorial : ℝ) / (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H)) <
      (∑ W ∈ T, w W.val) * (d : ℝ) ^ n) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
    ∃ W ∈ T, R * (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card < d ^ n := by
  letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
  let count (W : ↥S) := (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card
  change ∃ W ∈ T, R * count W < d ^ n
  by_contra! contra
  apply not_le_of_gt hgap
  have hp (W : ↥S) (hW : W ∈ T) : (d : ℝ) ^ n ≤ (R : ℝ) * (count W : ℝ) := by
    exact_mod_cast contra W hW
  calc
    (∑ W ∈ T, w W.val) * (d : ℝ) ^ n ≤ ∑ W ∈ T, (R : ℝ) * (w W.val * (count W : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun W hW => ?_
      rw [mul_left_comm (R : ℝ)]
      exact mul_le_mul_of_nonneg_left (hp W hW) (h.weight_nonneg W.val W.property)
    _ ≤ ∑ W : ↥S, (R : ℝ) * (w W.val * (count W : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun W _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h.weight_nonneg _ W.property) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (weighted_card_unit_largeCharacters_half_le S b w b' hb' h) (Nat.cast_nonneg _)

end BPSW.MasterException

#check @BPSW.MasterException.exists_sparse
#print axioms BPSW.MasterException.exists_sparse
