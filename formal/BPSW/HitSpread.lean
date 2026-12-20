import BPSW.HitMoment

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.HitSpread

variable {ι β : Type*}

noncomputable def fibre (labels : ι → Finset β) (I : Finset ι) (r : β) :=
  I.filter fun i => r ∈ labels i

noncomputable def spread (M : Finset β) (labels : ι → Finset β) (I : Finset ι) (p : β → ℝ) :=
  ∑ r ∈ M, second (fibre labels I r) labels p

noncomputable def energy (M : Finset β) (labels : ι → Finset β) (B : Finset ι) : ℝ :=
  ∑ r ∈ M, ((fibre labels B r).card : ℝ)^2

theorem mean_energy (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a => energy M labels (points I labels a)) = spread M labels I p := by
  have he (r : β) (a : Finset β) :
      fibre labels (points I labels a) r = points (fibre labels I r) labels a := by
    ext i
    simp only [fibre,points,Finset.mem_filter]
    tauto
  unfold expectation energy spread
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ =>
    HitMoment.sq M (fibre labels I r) labels p (fun i hi => h i (Finset.mem_filter.mp hi).1)

theorem second_le (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) (hp : ∀ r ∈ M, 0 ≤ p r) :
    second I labels p ≤ (∑ i ∈ I, ∏ r ∈ labels i, p r)^2 + spread M labels I p := by
  let f (i j : ι) := ∏ r ∈ labels i ∪ labels j, p r
  let g (i j : ι) (r : β) := if r ∈ labels i then if r ∈ labels j then f i j else 0 else 0
  have pos (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 0 ≤ f i j :=
    Finset.prod_nonneg fun r hr => hp r (Finset.union_subset (h i hi) (h j hj) hr)
  have he : spread M labels I p = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ M, g i j r := by
    unfold spread
    simp_rw [second,fibre,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ labels i <;> simp [g,f,hr]
  rw [he,pow_two,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hn (r) (_ : r ∈ M) : 0 ≤ g i j r :=
    ite_nonneg (ite_nonneg (pos i hi j hj) le_rfl) le_rfl
  by_cases hd : Disjoint (labels i) (labels j)
  · rw [Finset.prod_union hd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  obtain ⟨r,hri,hrj⟩ := Finset.not_disjoint_iff.mp hd
  refine le_add_of_nonneg_of_le (mul_nonneg
    (Finset.prod_nonneg fun r hr => hp r (h i hi hr))
    (Finset.prod_nonneg fun r hr => hp r (h j hj hr))) ?_
  exact (show f i j = g i j r by simp [g,hri,hrj]).trans_le
    (Finset.single_le_sum hn (h i hi hri))

noncomputable def trim (labels : ι → Finset β) (B : Finset ι) (D : ℕ) :=
  B.filter fun i => ∀ r ∈ labels i, (fibre labels B r).card ≤ D

theorem degree (labels : ι → Finset β) (B : Finset ι) (D : ℕ) (r : β) :
    (fibre labels (trim labels B D) r).card ≤ D := by
  by_cases hn : (fibre labels (trim labels B D) r).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hi
    have hh := (Finset.mem_filter.mp ht).2 r hr
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans hh
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty] using Nat.zero_le D

/-- Charging the lost points by the sum of squared degrees allows
one simultaneous trim before any adversarial deletion. -/
theorem removed (M : Finset β) (labels : ι → Finset β) (B : Finset ι) (D : ℕ)
    (h : ∀ i ∈ B, labels i ⊆ M) :
    (((B \ trim labels B D).card : ℝ) * (D + 1 : ℝ)) ≤ energy M labels B := by
  let V := M.filter fun r => D < (fibre labels B r).card
  have sub : B \ trim labels B D ⊆ V.biUnion (fibre labels B) := by
    intro i hi
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
    have hn' : ¬ ∀ r ∈ labels i, (fibre labels B r).card ≤ D :=
      fun hh => hn (Finset.mem_filter.mpr ⟨hb,hh⟩)
    push Not at hn'
    obtain ⟨r,hr,hd⟩ := hn'
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr ⟨h i hb hr,hd⟩,
      Finset.mem_filter.mpr ⟨hb,hr⟩⟩
  have hc : ((B \ trim labels B D).card : ℝ) ≤ ∑ r ∈ V, ((fibre labels B r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (D : ℝ) + 1)).trans ?_
  rw [Finset.sum_mul]
  have hv : V ⊆ M := Finset.filter_subset _ _
  unfold energy
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hv
    (fun _ _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro r hr
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show D + 1 ≤ (fibre labels B r).card from (Finset.mem_filter.mp hr).2)) (Nat.cast_nonneg _)

end BPSW.HitSpread

#check @BPSW.HitSpread.mean_energy
#check @BPSW.HitSpread.second_le
#check @BPSW.HitSpread.degree
#check @BPSW.HitSpread.removed
#print axioms BPSW.HitSpread.mean_energy
#print axioms BPSW.HitSpread.second_le
#print axioms BPSW.HitSpread.degree
#print axioms BPSW.HitSpread.removed
