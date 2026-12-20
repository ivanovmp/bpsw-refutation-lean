import BPSW.MasterSupport
import BPSW.JointBernoulli

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MasterThinning

open BPSW.JointBernoulli

variable {α β γ Ω : Type*}

private theorem sum_bernoulliWeight_eq_one (M : Finset β) (p : β → ℝ) :
    (∑ J ∈ M.powerset, bernoulliWeight M p J) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

/-- Under independent thinning, the weight of including a given support
is the product of its selection probabilities. -/
theorem sum_containing_eq_prod (M U : Finset β) (p : β → ℝ) (hUM : U ⊆ M) :
    (∑ J ∈ M.powerset.filter (fun J => U ⊆ J), bernoulliWeight M p J) =
      ∏ i ∈ U, p i := by
  let V := (M \ U).powerset
  have hDisj (J : Finset β) (hJ : J ∈ V) : Disjoint J U :=
    Finset.disjoint_left.mpr fun i hi hiU =>
      (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hJ) hi)).2 hiU
  have hSets : M.powerset.filter (fun J => U ⊆ J) = V.image (fun J => J ∪ U) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hJM, hUJ⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_image.mpr ⟨J \ U,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left U (Finset.mem_powerset.mp hJM)),
        Finset.sdiff_union_of_subset hUJ⟩
    · intro hJ
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset ((Finset.mem_powerset.mp hK).trans Finset.sdiff_subset) hUM),
        Finset.subset_union_right⟩
  have hInj : Set.InjOn (fun J : Finset β => J ∪ U) ↑V := by
    intro J hJ K hK hEq
    simpa only [Finset.union_sdiff_cancel_right (hDisj J hJ),
      Finset.union_sdiff_cancel_right (hDisj K hK)] using congrArg (· \ U) hEq
  rw [hSets, Finset.sum_image hInj]
  calc
    _ = ∑ J ∈ V, (∏ i ∈ U, p i) * bernoulliWeight (M \ U) p J := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hRest : M \ (J ∪ U) = (M \ U) \ J := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      rw [bernoulliWeight, Finset.prod_union (hDisj J hJ), hRest,
        bernoulliWeight, mul_comm (∏ i ∈ J, p i), mul_assoc]
    _ = _ := by
      rw [← Finset.mul_sum]
      change (∏ i ∈ U, p i) * (∑ J ∈ (M \ U).powerset, bernoulliWeight (M \ U) p J) = _
      rw [sum_bernoulliWeight_eq_one, mul_one]

private theorem bernoulliWeight_nonneg (M J : Finset β) (p : β → ℝ) (hJM : J ⊆ M)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ bernoulliWeight M p J :=
  mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (hJM hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

/-- Successful outcomes may contain arbitrary additional data. Their
weight over each selected subset is dominated by the independent marginal. -/
structure DominatedThinning (M : Finset β) (E : Finset Ω) (selected : Ω → Finset β)
    (p : β → ℝ) (w : Ω → ℝ) : Prop where
  subset_master : ∀ ω ∈ E, selected ω ⊆ M
  nonnegative : ∀ ω ∈ E, 0 ≤ w ω
  marginal_le : ∀ J ∈ M.powerset, (∑ ω ∈ E.filter (fun ω => selected ω = J), w ω) ≤
    bernoulliWeight M p J

/-- Restricting a nonnegative joint law with the stated thinning marginal
to successful outcomes preserves marginal domination. -/
theorem dominatedThinning_of_marginal_eq {M : Finset β} {E F : Finset Ω}
    {selected : Ω → Finset β} {p : β → ℝ} {w : Ω → ℝ}
    (hEF : E ⊆ F) (hSub : ∀ ω ∈ F, selected ω ⊆ M) (hw : ∀ ω ∈ F, 0 ≤ w ω)
    (hMarginal : ∀ J ∈ M.powerset,
      (∑ ω ∈ F.filter (fun ω => selected ω = J), w ω) = bernoulliWeight M p J) :
    DominatedThinning M E selected p w := by
  refine ⟨fun ω hω => hSub ω (hEF hω), fun ω hω => hw ω (hEF hω), ?_⟩
  intro J hJ
  rw [← hMarginal J hJ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.mpr
      ⟨hEF (Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2⟩)
    (fun ω hω _ => hw ω (Finset.mem_filter.mp hω).1)

/-- Domination of the marginal transfers every event on the selected set
to the independent thinning model. -/
theorem sum_event_le_marginal {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (event : Finset β → Prop) [DecidablePred event]
    [DecidablePred (fun ω => event (selected ω))] :
    (∑ ω ∈ E.filter (fun ω => event (selected ω)), w ω) ≤
      ∑ J ∈ M.powerset.filter event, bernoulliWeight M p J := by
  let E' := E.filter (fun ω => event (selected ω))
  let T := M.powerset.filter event
  have hMaps (ω : Ω) (hω : ω ∈ E') : selected ω ∈ T := by
    obtain ⟨hωE, he⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.subset_master ω hωE), he⟩
  change (∑ ω ∈ E', w ω) ≤ ∑ J ∈ T, bernoulliWeight M p J
  rw [← Finset.sum_fiberwise_of_maps_to hMaps w]
  apply Finset.sum_le_sum
  intro J hJ
  obtain ⟨hJM, he⟩ := Finset.mem_filter.mp hJ
  have heq : E'.filter (fun ω => selected ω = J) =
      E.filter (fun ω => selected ω = J) := by
    ext ω
    simp only [E', Finset.mem_filter]
    constructor
    · rintro ⟨⟨hωE, _⟩, hEq⟩
      exact ⟨hωE, hEq⟩
    · rintro ⟨hωE, hEq⟩
      exact ⟨⟨hωE, hEq.symm ▸ he⟩, hEq⟩
  rw [heq]
  exact h.marginal_le J hJM

/-- A support of size at least l has successful weight at most ρ^l when
every label is selected with probability at most ρ. -/
theorem sum_success_containing_le {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (U : Finset β) {ρ : ℝ} {l : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hSize : l ≤ U.card) :
    (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ ρ ^ l := by
  refine (sum_event_le_marginal h (fun J => U ⊆ J)).trans ?_
  by_cases hUM : U ⊆ M
  · rw [sum_containing_eq_prod M U p hUM]
    calc
      _ ≤ ρ ^ U.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun i hi => (hp i (hUM hi)).1)
          (fun i hi => (hp i (hUM hi)).2)
      _ ≤ _ := pow_le_pow_of_le_one hρ hρ1 hSize
  · have hEmpty : M.powerset.filter (fun J => U ⊆ J) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hJ
      obtain ⟨hJM, hUJ⟩ := Finset.mem_filter.mp hJ
      exact hUM (hUJ.trans (Finset.mem_powerset.mp hJM))
    rw [hEmpty, Finset.sum_empty]
    exact pow_nonneg hρ _


/-- The expected number of selected labels in X is the sum of the
individual probabilities over X intersected with the master. -/
theorem sum_card_inter_eq (M X : Finset β) (p : β → ℝ) :
    (∑ J ∈ M.powerset, bernoulliWeight M p J * ((X ∩ J).card : ℝ)) =
      ∑ i ∈ X ∩ M, p i := by
  calc
    _ = ∑ i ∈ X ∩ M, ∑ J ∈ M.powerset.filter (fun J => i ∈ X ∩ J), bernoulliWeight M p J := by
      apply MasterSupport.sum_weight_card_tags
      intro J hJ i hi
      obtain ⟨hiX, hiJ⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨hiX, Finset.mem_powerset.mp hJ hiJ⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiX, hiM⟩ := Finset.mem_inter.mp hi
      have hFilter : M.powerset.filter (fun J => i ∈ X ∩ J) =
          M.powerset.filter (fun J => ({i} : Finset β) ⊆ J) := by
        ext J
        simp [hiX]
      rw [hFilter, sum_containing_eq_prod M {i} p (Finset.singleton_subset_iff.mpr hiM),
        Finset.prod_singleton]

/-- The total successful weight on which more than k labels of X are
selected is at most |X|ρ/(k+1). -/
theorem sum_success_card_inter_gt_le {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (X : Finset β) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) :
    (∑ ω ∈ E.filter (fun ω => k < (X ∩ selected ω).card), w ω) ≤
      (X.card : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) := by
  refine (sum_event_le_marginal h (fun J => k < (X ∩ J).card)).trans ?_
  let F := M.powerset.filter (fun J => k < (X ∩ J).card)
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  change (∑ J ∈ F, bernoulliWeight M p J) ≤ (X.card : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)
  apply (le_div_iff₀ hk).mpr
  have hw (J : Finset β) (hJ : J ∈ M.powerset) : 0 ≤ bernoulliWeight M p J :=
    bernoulliWeight_nonneg M J p (Finset.mem_powerset.mp hJ)
      (fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans hρ1⟩)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ J ∈ F, bernoulliWeight M p J * ((X ∩ J).card : ℝ) := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨hJM, hCard⟩ := Finset.mem_filter.mp hJ
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hCard) (hw J hJM)
    _ ≤ ∑ J ∈ M.powerset, bernoulliWeight M p J * ((X ∩ J).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun J hJ _ => mul_nonneg (hw J hJ) (Nat.cast_nonneg _))
    _ = ∑ i ∈ X ∩ M, p i := sum_card_inter_eq M X p
    _ ≤ ∑ _i ∈ X ∩ M, ρ :=
      Finset.sum_le_sum (fun i hi => (hp i (Finset.mem_inter.mp hi).2).2)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : X ∩ M ⊆ X)) hρ

/-- A direct availability criterion when successful outcomes have an
independent thinning marginal bound, with arbitrary further selections. -/
theorem available_of_thinning (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X M : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {B D m r l N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M E selected p w)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      MasterSupport.Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ))
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    MasterStages.Available high full tag valid B D m r X :=
  MasterSupport.available_of_weighted_support high full tag valid X E T tags selected w
    (pow_nonneg hρ l) h.nonnegative hTags hRecord
    (fun U hU => sum_success_containing_le h U hρ hρ1 hp hU) hLower hNeed

end BPSW.MasterThinning

#check @BPSW.MasterThinning.sum_containing_eq_prod
#check @BPSW.MasterThinning.dominatedThinning_of_marginal_eq
#check @BPSW.MasterThinning.sum_event_le_marginal
#check @BPSW.MasterThinning.sum_success_containing_le
#check @BPSW.MasterThinning.sum_card_inter_eq
#check @BPSW.MasterThinning.sum_success_card_inter_gt_le
#check @BPSW.MasterThinning.available_of_thinning
#print axioms BPSW.MasterThinning.sum_containing_eq_prod
#print axioms BPSW.MasterThinning.dominatedThinning_of_marginal_eq
#print axioms BPSW.MasterThinning.sum_event_le_marginal
#print axioms BPSW.MasterThinning.sum_success_containing_le
#print axioms BPSW.MasterThinning.sum_card_inter_eq
#print axioms BPSW.MasterThinning.sum_success_card_inter_gt_le
#print axioms BPSW.MasterThinning.available_of_thinning
