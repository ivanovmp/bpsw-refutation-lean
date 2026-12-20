import BPSW.MinorPinned

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRecode


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned BPSW.MinorPaired
variable {γ δ : Type} {E' : Finset γ} {R' : Finset δ} {s' t' : δ → γ}
  {G : α → Prop} {G' : γ → Prop} {a : α → γ} {d : β → δ}

def Each (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (n : ℕ) (H : β → Prop) : Prop :=
  ∀ p ∈ paths E R s t n, G (stop t p) → ∀ i, H (p i)

structure Maps (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (E' : Finset γ) (R' : Finset δ) (s' t' : δ → γ) (G' : γ → Prop)
    (n : ℕ) (a : α → γ) (d : β → δ) : Prop where
  edge : Each E R s t G n fun e =>
    d e ∈ usable E' R' s' t' ∧ s' (d e) = a (s e) ∧ t' (d e) = a (t e)
  last : ∀ x ∈ E, G x → G' (a x)

def liftPair (d : β → δ) (z : Word β n × Word β n) :=
  (d ∘ z.1,d ∘ z.2)

variable (h : Maps E R s t G E' R' s' t' G' n a d)
include h in
theorem single {p : Word β n} (hp : p ∈ paths E R s t n) (hg : G (stop t p)) :
    d ∘ p ∈ paths E' R' s' t' n ∧ G' (stop t' (d ∘ p)) ∧ start s' (d ∘ p) = a (start s p) := by
  have hh := h.edge p hp hg
  refine ⟨mem_path.mpr ⟨fun i => (hh i).1,?_⟩,?_,(hh 0).2.1⟩
  · intro i
    exact (hh i.castSucc).2.2.trans ((congrArg a ((mem_path.mp hp).2 i)).trans
      (hh i.succ).2.1.symm)
  rw [stop,Function.comp_apply,(hh (Fin.last n)).2.2]
  exact h.last _ (MinorPath.stop_mem hp) hg

include h in
theorem pair {z : Word β n × Word β n} (hz : z ∈ pinned E R s t G n) :
    liftPair d z ∈ pinned E' R' s' t' G' n := by
  obtain ⟨hl,hr,he,hgl,hgr⟩ := mem.mp hz
  obtain ⟨hl',hg',he'⟩ := single h hl hgl
  obtain ⟨hr',hh',hf'⟩ := single h hr hgr
  exact mem.mpr ⟨hl',hr',he'.trans ((congrArg a he).trans hf'.symm),hg',hh'⟩

theorem inverse {r : δ → β} (hi : Each E R s t G n (fun e => r (d e) = e))
    {z : Word β n × Word β n} (hz : z ∈ pinned E R s t G n) :
    liftPair r (liftPair d z) = z := by
  obtain ⟨hl,hr,_,hgl,hgr⟩ := mem.mp hz
  exact Prod.ext (funext (hi _ hl hgl)) (funext (hi _ hr hgr))

theorem weight {k : β → ℂ} {k' : δ → ℂ} (w : ℝ)
    (he : Each E R s t G n (fun e => k' (d e) = k e)) {z : Word β n × Word β n}
    (hz : z ∈ pinned E R s t G n) :
    amplitude w k' (liftPair d z) = amplitude w k z := by
  obtain ⟨hl,hr,_,hgl,hgr⟩ := mem.mp hz
  have eq (p : Word β n) (hp : p ∈ paths E R s t n) (hg : G (stop t p)) :
      coeff k' (d ∘ p) = coeff k p :=
    Finset.prod_congr rfl fun i _ => he p hp hg i
  simp only [amplitude,liftPair,eq _ hl hgl,eq _ hr hgr]

end BPSW.MinorRecode

#check @BPSW.MinorRecode.single
#check @BPSW.MinorRecode.pair
#check @BPSW.MinorRecode.inverse
#check @BPSW.MinorRecode.weight
#print axioms BPSW.MinorRecode.single
#print axioms BPSW.MinorRecode.pair
#print axioms BPSW.MinorRecode.inverse
#print axioms BPSW.MinorRecode.weight
