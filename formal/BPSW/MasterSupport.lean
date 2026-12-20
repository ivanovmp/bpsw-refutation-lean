import BPSW.MasterStages
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MasterSupport

variable {α β γ Ω : Type*}

/-- Sum the weight once for each admissible tag, or sum the weight of all
experiments admitting each tag. -/
theorem sum_weight_card_tags (E : Finset Ω) (T : Finset γ) (tags : Ω → Finset γ)
    (w : Ω → ℝ) (hTags : ∀ ω ∈ E, tags ω ⊆ T) :
    (∑ ω ∈ E, w ω * ((tags ω).card : ℝ)) =
      ∑ t ∈ T, ∑ ω ∈ E.filter (fun ω => t ∈ tags ω), w ω := by
  calc
    _ = ∑ ω ∈ E, ∑ t ∈ T, if t ∈ tags ω then w ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hTags ω hω), Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ t ∈ T, ∑ ω ∈ E, if t ∈ tags ω then w ω else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter]

/-- At a fixed tag, each support is charged at most c. Summing the upper
bounds over distinct supports bounds the weight of experiments with a
witness. -/
private theorem weight_le_card_supports_mul (E : Finset Ω)
    (F : Finset Ω) (hF : F ⊆ E) (selected : Ω → Finset β)
    (S : Finset (Finset β)) (w : Ω → ℝ) {c : ℝ}
    (hw : ∀ ω ∈ E, 0 ≤ w ω)
    (hCover : ∀ ω ∈ F, ∃ U ∈ S, U ⊆ selected ω)
    (hCap : ∀ U ∈ S, (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ c) :
    (∑ ω ∈ F, w ω) ≤ (S.card : ℝ) * c := by
  let tags (ω : Ω) : Finset (Finset β) := S.filter fun U => U ⊆ selected ω
  calc
    _ ≤ ∑ ω ∈ F, w ω * ((tags ω).card : ℝ) := by
      apply Finset.sum_le_sum
      intro ω hω
      obtain ⟨U, hU, hSub⟩ := hCover ω hω
      have hCard : 1 ≤ ((tags ω).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hSub⟩⟩)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hCard (hw ω (hF hω))
    _ = ∑ U ∈ S, ∑ ω ∈ F.filter (fun ω => U ∈ tags ω), w ω := by
      convert sum_weight_card_tags F S tags w (fun _ _ => Finset.filter_subset _ _) using 1
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      simp only [Finset.mem_filter]
    _ ≤ ∑ _U ∈ S, c := by
      apply Finset.sum_le_sum
      intro U hU
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hCap U hU)
      · intro ω hω
        obtain ⟨hωF, hTag⟩ := Finset.mem_filter.mp hω
        exact Finset.mem_filter.mpr ⟨hF hωF, (Finset.mem_filter.mp hTag).2⟩
      · intro ω hω _
        exact hw ω (Finset.mem_filter.mp hω).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A single valid record for one tag, with a large support and with its
full support avoiding the previously chosen coordinates X. -/
def Eligible (high full : α → Finset β) (tag : α → γ) (valid : α → Prop)
    (X : Finset β) (D l : ℕ) (t : γ) (a : α) : Prop :=
  valid a ∧ tag a = t ∧ high a ⊆ full a ∧ (full a).card ≤ D ∧
    (∀ p ∈ X, p ∉ full a) ∧ l ≤ (high a).card

/-- The weighted lower bound produces a common tag with at least N
different high supports, represented by valid records on that tag. -/
theorem exists_common_support_records (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (w : Ω → ℝ)
    {D l N : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ ω ∈ E, 0 ≤ w ω)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hCap : ∀ U : Finset β, l ≤ U.card →
      (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ c)
    (hLower : (T.card : ℝ) * c * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ)) :
    ∃ (A : Finset α) (t : γ), t ∈ T ∧ N ≤ A.card ∧ Set.InjOn high ↑A ∧
      ∀ a ∈ A, Eligible high full tag valid X D l t a := by
  have hTag : ∃ t ∈ T, c * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E.filter (fun ω => t ∈ tags ω), w ω := by
    by_contra! hNone
    apply (not_le_of_gt hLower)
    rw [sum_weight_card_tags E T tags w hTags]
    calc
      _ ≤ ∑ _t ∈ T, c * ((N - 1 : ℕ) : ℝ) := Finset.sum_le_sum hNone
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  obtain ⟨t, ht, hMass⟩ := hTag
  let F := E.filter fun ω => t ∈ tags ω
  have hFor (ω : ↥F) : ∃ a : α,
      Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω.val := by
    obtain ⟨hω, htω⟩ := Finset.mem_filter.mp ω.property
    exact hRecord ω.val hω t htω
  let a (ω : ↥F) : α := Classical.choose (hFor ω)
  have ha (ω : ↥F) :
      Eligible high full tag valid X D l t (a ω) ∧ high (a ω) ⊆ selected ω.val :=
    Classical.choose_spec (hFor ω)
  let S := F.attach.image fun ω => high (a ω)
  have hSize (U : Finset β) (hU : U ∈ S) : l ≤ U.card := by
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hU
    exact (ha ω).1.2.2.2.2.2
  have hCover (ω : Ω) (hω : ω ∈ F) : ∃ U ∈ S, U ⊆ selected ω := by
    let ω' : ↥F := ⟨ω, hω⟩
    exact ⟨high (a ω'), Finset.mem_image_of_mem _ (Finset.mem_attach F ω'), (ha ω').2⟩
  have hBound : (∑ ω ∈ F, w ω) ≤ (S.card : ℝ) * c :=
    weight_le_card_supports_mul E F (Finset.filter_subset _ _) selected S w hw hCover
      (fun U hU => hCap U (hSize U hU))
  have hMany : N ≤ S.card := by
    by_contra hNot
    have hSmall : S.card ≤ N - 1 := Nat.le_pred_of_lt (Nat.lt_of_not_ge hNot)
    have hSmallR : (S.card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hSmall
    have hh := hBound.trans (mul_le_mul_of_nonneg_right hSmallR hc)
    exact (not_le_of_gt hMass) (hh.trans_eq (mul_comm _ _))
  have hRepresentative (U : ↥S) : ∃ a : α,
      high a = U.val ∧ Eligible high full tag valid X D l t a := by
    obtain ⟨ω, _, hEq⟩ := Finset.mem_image.mp U.property
    exact ⟨a ω, hEq, (ha ω).1⟩
  let rep (U : ↥S) : α := Classical.choose (hRepresentative U)
  have hRep (U : ↥S) : high (rep U) = U.val ∧ Eligible high full tag valid X D l t (rep U) :=
    Classical.choose_spec (hRepresentative U)
  have hRepInj : Function.Injective rep := by
    intro U V hEq
    exact Subtype.ext ((hRep U).1.symm.trans ((congrArg high hEq).trans (hRep V).1))
  let A := S.attach.image rep
  have hCard : A.card = S.card := by
    simp only [A, Finset.card_image_of_injective _ hRepInj, Finset.card_attach]
  refine ⟨A, t, ht, hCard ▸ hMany, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hEq
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp ha₂
    exact congrArg rep (Subtype.ext ((hRep U).1.symm.trans (hEq.trans (hRep V).1)))
  · intro a ha'
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp ha'
    exact (hRep U).2

/-- The double count supplies the exact availability hypothesis used to
build a stage in the triangular construction. -/
theorem available_of_weighted_support (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (w : Ω → ℝ)
    {B D m r l N : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ ω ∈ E, 0 ≤ w ω)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hCap : ∀ U : Finset β, l ≤ U.card →
      (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ c)
    (hLower : (T.card : ℝ) * c * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ))
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    MasterStages.Available high full tag valid B D m r X := by
  obtain ⟨A, t, _, hMany, hInj, hGood⟩ :=
    exists_common_support_records high full tag valid X E T tags selected w hc hw hTags
      hRecord hCap hLower
  refine ⟨A, t, ?_, hInj, hNeed.trans (Nat.mul_le_mul_left _ hMany)⟩
  intro a ha
  obtain ⟨hValid, hTag, hSub, hCard, hAvoid, _⟩ := hGood a ha
  exact ⟨hValid, hTag, hSub, hCard, hAvoid⟩

end BPSW.MasterSupport

#check @BPSW.MasterSupport.sum_weight_card_tags
#check @BPSW.MasterSupport.exists_common_support_records
#check @BPSW.MasterSupport.available_of_weighted_support
#print axioms BPSW.MasterSupport.sum_weight_card_tags
#print axioms BPSW.MasterSupport.exists_common_support_records
#print axioms BPSW.MasterSupport.available_of_weighted_support
