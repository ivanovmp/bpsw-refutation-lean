import BPSW.ArcSchur

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcShift


variable {α : Type} {E : Finset α} {n : α → ℤ} {J : Finset ℤ} {f : α → ℝ} {w : ℤ → ℝ}

private theorem row {F : Finset α} {u : α → ℤ} (hw : ∀ t, 0 ≤ w t)
    (hu : ∀ x ∈ F, u x ∈ J) (hi : Set.InjOn u F) :
    (∑ x ∈ F, w (u x)) ≤ ∑ t ∈ J, w t := by
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hu) fun t _ _ => hw t

theorem bound (hw : ∀ t, 0 ≤ w t) (hJ : ∀ x ∈ E, ∀ y ∈ E, n x - n y ∈ J)
    (hi : ∀ x ∈ E, ∀ y ∈ E, f x ≠ 0 → f y ≠ 0 → n x = n y → x = y) :
    (∑ x ∈ E, ∑ y ∈ E, w (n x - n y) * (f x * f y)) ≤
      (∑ t ∈ J, w t) * (∑ x ∈ E, f x ^ 2) := by
  let F := E.filter fun x => f x ≠ 0
  let R := ∑ t ∈ J, w t
  have he (x : α) (hx : x ∈ F) : x ∈ E ∧ f x ≠ 0 := Finset.mem_filter.mp hx
  have hinj : Set.InjOn n F := fun x hx y hy => hi x (he x hx).1 y (he y hy).1
    (he x hx).2 (he y hy).2
  have hl (x : α) (hx : x ∈ F) : (∑ y ∈ F, w (n x - n y)) ≤ R :=
    row hw (fun y hy => hJ x (he x hx).1 y (he y hy).1)
      (fun a ha b hb hab => hinj ha hb (by omega))
  have hr (y : α) (hy : y ∈ F) : (∑ x ∈ F, w (n x - n y)) ≤ R :=
    row hw (fun x hx => hJ x (he x hx).1 y (he y hy).1)
      (fun a ha b hb hab => hinj ha hb (by omega))
  have hL : (∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * f x ^ 2) ≤ R * ∑ x ∈ F, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hl x hx) (sq_nonneg _)
  have hR : (∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * f y ^ 2) ≤ R * ∑ y ∈ F, f y ^ 2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr y hy) (sq_nonneg _)
  have hs : (∑ x ∈ E, ∑ y ∈ E, w (n x - n y) * (f x * f y)) =
      ∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * (f x * f y) := by
    unfold F
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = 0
    · simp [hx]
    rw [if_pos hx]
    exact Finset.sum_congr rfl fun y _ => by by_cases hy : f y = 0 <;> simp [hy]
  have hss : (∑ x ∈ E, f x ^ 2) = ∑ x ∈ F, f x ^ 2 := by
    unfold F
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : f x = 0 <;> simp [hx]
  rw [hs,hss]
  suffices hh : 2 * (∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * (f x * f y)) ≤
      R * (∑ x ∈ F, f x ^ 2) + R * (∑ x ∈ F, f x ^ 2) by
    change _ ≤ R * _
    linarith only [hh]
  refine le_trans ?_ (add_le_add hL hR)
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  linarith only [mul_nonneg (hw (n x - n y)) (sq_nonneg (f x - f y))]

end BPSW.ArcShift

#check @BPSW.ArcShift.bound
#print axioms BPSW.ArcShift.bound
