import BPSW.HitOverlap

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.HitSpread BPSW.HitOverlap

namespace BPSW.HitPool

variable {ι : Type*}

noncomputable def links (I : Finset ι) (w : ι → Finset ℕ) (r : ℕ) :=
  (fibre w I r).card

/-- Count a shared label by summing first over its carriers.
Including the diagonal here preserves the upper bound. -/
theorem count (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (q : ℕ → ℝ)
    (h : ∀ i ∈ I, w i ⊆ S) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i ∩ w j, q r) =
      ∑ r ∈ S, (links I w r : ℝ)^2 * q r := by
  let f (i j : ι) (r : ℕ) := if r ∈ w i ∩ w j then q r else 0
  have he (i) (hi : i ∈ I) (j) : (∑ r ∈ w i ∩ w j, q r) = ∑ r ∈ S, f i j r := by
    have hh : S.filter (fun r => r ∈ w i ∩ w j) = w i ∩ w j := by
      ext r
      exact Finset.mem_filter.trans (and_iff_right_of_imp fun hr => h i hi (Finset.mem_inter.mp hr).1)
    unfold f
    rw [← Finset.sum_filter,hh]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ S, f i j r := Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun j _ => he i hi j
    _ = ∑ r ∈ S, ∑ i ∈ I, ∑ j ∈ I, f i j r := by
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      let V := fibre w I r
      calc
        _ = ∑ _i ∈ V, ∑ _j ∈ V, q r := by
          unfold V fibre
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hr : r ∈ w i
          · simp only [f,Finset.mem_inter,hr,true_and,if_true,Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ => by by_cases hj : r ∈ w j <;> simp [hj]
          · simp [f,hr]
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,links,V,pow_two,mul_assoc]

theorem price (S : Finset ℕ) (p : ℕ → ℝ) {η : ℝ} (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, 0 ≤ p r) (hl : ∀ r ∈ S, 1 / p r ≤ η * r)
    {D : ℕ} (hd : S.card ≤ D) :
    (S.card : ℝ) / (∏ r ∈ S, p r) ≤
      (∑ r ∈ S, 1 / p r) + D * η^2 * (∏ r ∈ S, (r : ℝ)) := by
  by_cases hs : S.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
    positivity
  by_cases h1 : S.card = 1
  · obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.card_singleton,Nat.cast_one,Finset.prod_singleton,Finset.sum_singleton]
    exact le_add_of_nonneg_right (by positivity)
  have he2 : (2 : ℕ) ≤ S.card := by omega
  have hh : (1:ℝ) / (∏ r ∈ S, p r) ≤ η^2 * (∏ r ∈ S, (r:ℝ)) := by
    calc
      _ = ∏ r ∈ S, 1 / p r := by rw [Finset.prod_div_distrib,Finset.prod_const_one]
      _ ≤ ∏ r ∈ S, η * r :=
        Finset.prod_le_prod (fun r hr => div_nonneg zero_le_one (hp r hr)) hl
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he he' he2) (by positivity)
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun r hr => div_nonneg zero_le_one (hp r hr)) ?_
  rw [mul_assoc,← mul_one_div]
  exact mul_le_mul (Nat.cast_le.mpr hd) hh
    (div_nonneg zero_le_one (Finset.prod_nonneg hp)) (Nat.cast_nonneg _)

noncomputable def overlap (I : Finset ι) (w : ι → Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I.erase i, ∏ r ∈ w i ∩ w j, (r : ℝ)

theorem bound (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    (h : ∀ i ∈ I, w i ⊆ S) {η : ℝ} (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, 0 ≤ p r) (hl : ∀ i ∈ I, ∀ r ∈ w i, 1 / p r ≤ η * r)
    {D : ℕ} (hd : ∀ i ∈ I, (w i).card ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, term w p i j) ≤
      (∑ r ∈ S, (links I w r : ℝ)^2 * (1 / p r)) + D * η^2 * overlap I w := by
  rw [← count S I w (fun r => 1 / p r) h,overlap,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  have hs : (∑ j ∈ I.erase i, ∑ r ∈ w i ∩ w j, 1 / p r) ≤ ∑ j ∈ I, ∑ r ∈ w i ∩ w j, 1 / p r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ hr => div_nonneg zero_le_one (hp _ (h i hi (Finset.mem_inter.mp hr).1))
  refine le_trans ?_ (add_le_add hs le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold term
  rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from Subsingleton.elim _ _]
  exact price (w i ∩ w j) p he he'
    (fun r hr => hp _ (h i hi (Finset.mem_inter.mp hr).1))
    (fun r hr => hl i hi r (Finset.mem_inter.mp hr).1)
    ((Finset.card_le_card Finset.inter_subset_left).trans (hd i hi))

end BPSW.HitPool

#check @BPSW.HitPool.count
#check @BPSW.HitPool.price
#check @BPSW.HitPool.bound
#print axioms BPSW.HitPool.count
#print axioms BPSW.HitPool.price
#print axioms BPSW.HitPool.bound
