import BPSW.MinorPaired
import BPSW.MinorRoot

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPinned


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPath BPSW.MinorNear BPSW.MinorRoot BPSW.MinorPaired

noncomputable def pinned (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (n : ℕ) :=
  ((paths E R s t n) ×ˢ (paths E R s t n)).filter fun z =>
    start s z.1 = start s z.2 ∧ G (stop t z.1) ∧ G (stop t z.2)

theorem mem {G : α → Prop} {z : Word β n × Word β n} :
    z ∈ pinned E R s t G n ↔ z.1 ∈ paths E R s t n ∧ z.2 ∈ paths E R s t n ∧
      start s z.1 = start s z.2 ∧ G (stop t z.1) ∧ G (stop t z.2) := by
  simp only [pinned,Finset.mem_filter,Finset.mem_product,and_assoc]

def endAt (P : α → Pos) (g : Root) (x : α) := P x = (g.1,g.2.1)

theorem unique {U V : ℕ} (hU : 0 < U) (hV : 0 < V) {p : Pos}
    (hu : U ≤ p.1 ∧ p.1 ≤ 16*U) (hv : V < p.2 ∧ p.2 ≤ 2*V) (hp : p.1.Coprime p.2) :
    ∃! g : Root, g ∈ roots U V ∧ p = (g.1,g.2.1) := by
  obtain ⟨d,hd,h⟩ := MinorRoot.exists_unique hU hV hu.1 hu.2 hv.1 hv.2 hp
  refine ⟨(p.1,p.2,d),⟨hd,rfl⟩,?_⟩
  rintro ⟨u,s,r⟩ ⟨hr,he⟩
  change p = (u,s) at he
  subst p
  exact congrArg (fun z => (u,s,z)) (h r hr)

theorem group {U V : ℕ} (hU : 0 < U) (hV : 0 < V) {P : α → Pos}
    (h : ∀ x ∈ E, (U ≤ (P x).1 ∧ (P x).1 ≤ 16*U) ∧
      (V < (P x).2 ∧ (P x).2 ≤ 2*V) ∧ (P x).1.Coprime (P x).2)
    (k : β → ℂ) (w : ℝ) (n : ℕ) :
    (MinorReturn.moment E (kernel R s t k) P w (n+1):ℂ) =
      ∑ g ∈ roots U V, ∑ z ∈ pinned E R s t (endAt P g) n, amplitude w k z := by
  have eq (g : Root) :
      pinned E R s t (endAt P g) n =
      (pairs E R s t P n).filter (fun z => endAt P g (stop t z.1)) := by
    ext z
    simp only [mem,Finset.mem_filter,pairs,Finset.mem_product,endAt]
    grind
  rw [moment_eq]
  simp_rw [eq,Finset.sum_filter]
  rw [Finset.sum_comm (s:=roots U V)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hx := stop_mem (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  obtain ⟨hu,hv,hp⟩ := h _ hx
  obtain ⟨g,⟨hg,he⟩,ht⟩ := unique hU hV hu hv hp
  rw [Finset.sum_eq_single_of_mem g hg,if_pos (show endAt P g (stop t z.1) from he)]
  intro r hr hn
  exact if_neg fun he' => hn (ht r ⟨hr,he'⟩)

end BPSW.MinorPinned

#check @BPSW.MinorPinned.mem
#check @BPSW.MinorPinned.unique
#check @BPSW.MinorPinned.group
#print axioms BPSW.MinorPinned.mem
#print axioms BPSW.MinorPinned.unique
#print axioms BPSW.MinorPinned.group
