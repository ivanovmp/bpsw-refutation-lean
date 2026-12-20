import BPSW.GramBuckets
import BPSW.GramIntervals
import Mathlib.NumberTheory.Harmonic.Bounds

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramBucketSum


open BPSW.GramProgression BPSW.GramBuckets
variable {G d : ℕ} [NeZero G] {ξ : ZMod G} {A R : ℝ}

theorem nonneg (hA : 0 ≤ A) (d j : ℕ) : 0 ≤ fee d A j := by
  unfold fee
  split
  · exact hA
  · positivity

theorem total (A : ℝ) (d : ℕ) :
    (∑ j ∈ Finset.Icc 0 d, fee d A j) ≤ A+(d:ℝ)*(1+Real.log d) := by
  have he : Finset.Icc 0 d = insert 0 (Finset.Icc 1 d) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert (by simp),show fee d A 0 = A by simp [fee]]
  apply add_le_add_right
  calc
    _ = (d:ℝ) * ∑ j ∈ Finset.Icc 1 d, 1/(j:ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [fee,if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1),← mul_div_assoc,mul_one]
    _ = (d:ℝ) * (_root_.harmonic d:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [one_div,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log d) (Nat.cast_nonneg d)

theorem block (hs : Separate ξ d) (hA : 0 ≤ A) (E : Finset ℤ)
    (he : ∀ x ∈ E, ∀ y ∈ E, 2*|x-y| ≤ (d:ℤ)) :
    (∑ h ∈ E, fee d A (bin d ξ h)) ≤ 2*(A+(d:ℝ)*(1+Real.log d)) := by
  let B := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 0 d
  let f (u : Bool × ℕ) := fee d A u.2
  have hsub : E.image (slot d ξ) ⊆ B :=
    Finset.image_subset_iff.mpr fun h _ =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨Nat.zero_le _,bin_le d ξ h⟩⟩
  change (∑ h ∈ E, f (slot d ξ h)) ≤ _
  rw [← Finset.sum_image (inj hs E he)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => nonneg hA _ _)).trans ?_
  unfold B
  rw [Finset.sum_product]
  change (∑ _ : Bool, ∑ j ∈ Finset.Icc 0 d, fee d A j) ≤ _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (total _ _) (by norm_num)

theorem bound (hs : Separate ξ d) (hd : 2 ≤ d) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (E : Finset ℤ) (he : ∀ x ∈ E, ∀ y ∈ E, |(x:ℝ)-y| ≤ R) :
    (∑ h ∈ E, fee d A (bin d ξ h)) ≤
      (1+2*R/(d:ℝ))*(2*(A+(d:ℝ)*(1+Real.log d))) := by
  have hl := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast (by omega : 1 ≤ d))
  exact GramIntervals.bound hd hR (by positivity) E he _ (fun T _ hT => block hs hA T hT)

end BPSW.GramBucketSum

#check @BPSW.GramBucketSum.nonneg
#check @BPSW.GramBucketSum.total
#check @BPSW.GramBucketSum.block
#check @BPSW.GramBucketSum.bound
#print axioms BPSW.GramBucketSum.nonneg
#print axioms BPSW.GramBucketSum.total
#print axioms BPSW.GramBucketSum.block
#print axioms BPSW.GramBucketSum.bound
