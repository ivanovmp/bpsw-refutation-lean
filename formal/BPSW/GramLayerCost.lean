import BPSW.GramBucketSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramLayerCost


open BPSW.GramProgression BPSW.GramBuckets
variable {G d : ℕ} [NeZero G] {ξ : ZMod G} {A R B : ℝ}

theorem layers {α : Type} (E : Finset α) (j : α → ℤ) (f : α → ℂ)
    (hs : Separate ξ d) (hd : 2 ≤ d) (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(j x:ℝ)-j y| ≤ R)
    (hcard : ∀ t ∈ E.image j, ((E.filter fun x => j x = t).card:ℝ) ≤ A)
    (hf : ∀ x ∈ E, ‖f x‖ ≤ B * fee d A (bin d ξ (j x))) :
    (∑ x ∈ E, ‖f x‖) ≤ A*B*((1+2*R/(d:ℝ))*(2*(A+(d:ℝ)*(1+Real.log d)))) := by
  have he : ∀ a ∈ E.image j, ∀ b ∈ E.image j, |(a:ℝ)-b| ≤ R := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact hdiam x hx y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (GramBucketSum.bound hs hd hA hR _ he)
    (mul_nonneg hA hB))
  have hm : Set.MapsTo j E (E.image j) := fun _ hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => ‖f x‖),Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [mul_assoc]
  have hn := mul_nonneg hB (GramBucketSum.nonneg hA d (bin d ξ t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcard t ht) hn)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hx
  rw [← hj]
  exact hf x hx

theorem row {α : Type} (E : Finset α) (j : α → ℤ) (f : α → ℂ)
    (hs : Separate ξ d) (hd : 2 ≤ d) (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(j x:ℝ)-j y| ≤ R)
    (hcard : ∀ t ∈ E.image j, ((E.filter fun x => j x = t).card:ℝ) ≤ A)
    (hf : ∀ x ∈ E, ∃ (S : Finset ℤ) (g : ℤ → ℂ), (S.card:ℝ) ≤ B ∧ f x = ∑ k ∈ S, g k ∧
      ∀ k ∈ S, ∃ (a : ℤ) (M : ℕ), (M:ℝ) ≤ A ∧
        g k = ∑ i ∈ Finset.range M, phase ξ (a+j x*i)) :
    (∑ x ∈ E, ‖f x‖) ≤ A*B*((1+2*R/(d:ℝ))*(2*(A+(d:ℝ)*(1+Real.log d)))) := by
  refine layers E j f hs hd hA hR hB hdiam hcard ?_
  intro x hx
  obtain ⟨S,g,hS,hf,hg⟩ := hf x hx
  rw [hf]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS (GramBucketSum.nonneg hA d (bin d ξ (j x))))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨a,M,hm,hg⟩ := hg k hk
  rw [hg]
  exact GramProgression.bound hm d ξ (j x) a

end BPSW.GramLayerCost

#check @BPSW.GramLayerCost.layers
#check @BPSW.GramLayerCost.row
#print axioms BPSW.GramLayerCost.layers
#print axioms BPSW.GramLayerCost.row
