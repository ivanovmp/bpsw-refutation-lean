import BPSW.MinorPinned

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorVisits


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned
variable {D : Finset α}

noncomputable def points (s t : β → α) (p : Word β n) :=
  Finset.univ.image (s ∘ p) ∪ Finset.univ.image (t ∘ p)

noncomputable def visits (s t : β → α) (z : Word β n × Word β n) :=
  points s t z.1 ∪ points s t z.2

private theorem subset {p : Word β n} :
    points s t p ⊆ D ↔ ∀ i, s (p i) ∈ D ∧ t (p i) ∈ D := by
  simp only [points,Finset.union_subset_iff,Finset.image_subset_iff,Function.comp_apply,
    Finset.mem_univ,forall_const,forall_and]

theorem path_iff (h : D ⊆ E) (p : Word β n) :
    p ∈ paths D R s t n ↔ p ∈ paths E R s t n ∧ points s t p ⊆ D := by
  rw [mem_path,mem_path,subset]
  simp only [usable,Finset.mem_filter]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨⟨fun i => ⟨(hl i).1,h (hl i).2.1,h (hl i).2.2⟩,hr⟩,fun i => (hl i).2⟩
  rintro ⟨⟨hl,hr⟩,hs⟩
  exact ⟨fun i => ⟨(hl i).1,hs i⟩,hr⟩

theorem restrict (h : D ⊆ E) (R : Finset β) (s t : β → α) (G : α → Prop) (n : ℕ) :
    pinned D R s t G n = (pinned E R s t G n).filter fun z => visits s t z ⊆ D := by
  ext z
  rw [Finset.mem_filter,mem,mem,path_iff h,path_iff h,visits,Finset.union_subset_iff]
  tauto

theorem count (s t : β → α) (z : Word β n × Word β n) :
    (visits s t z).card ≤ 4*(n+1) := by
  have hh (p : Word β n) : (points s t p).card ≤ (n+1)+(n+1) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_)) <;> simp
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (hh z.1) (hh z.2)).trans (by omega))

end BPSW.MinorVisits

#check @BPSW.MinorVisits.path_iff
#check @BPSW.MinorVisits.restrict
#check @BPSW.MinorVisits.count
#print axioms BPSW.MinorVisits.path_iff
#print axioms BPSW.MinorVisits.restrict
#print axioms BPSW.MinorVisits.count
