import BPSW.MinorPush
import Mathlib.Algebra.BigOperators.Fin

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorWord


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

abbrev Word (β : Type) (n : ℕ) := Fin (n+1) → β
def start (s : β → α) (p : Word β n) := s (p 0)
def stop (t : β → α) (p : Word β n) := t (p (Fin.last n))
noncomputable def coeff (k : β → ℂ) (p : Word β n) := ∏ i, k (p i)

noncomputable def usable (E : Finset α) (R : Finset β) (s t : β → α) :=
  R.filter fun e => s e ∈ E ∧ t e ∈ E

noncomputable def paths (E : Finset α) (R : Finset β) (s t : β → α) (n : ℕ) :
    Finset (Word β n) :=
  (Fintype.piFinset (fun _ => usable E R s t)).filter fun p =>
    ∀ i : Fin n, t (p i.castSucc) = s (p i.succ)

theorem row (k : β → ℂ) (f : α → ℂ) {x : α} (hx : x ∈ E) :
    act E (kernel R s t k) f x =
      ∑ e ∈ usable E R s t, if s e = x then k e*f (t e) else 0 := by
  simp only [act,kernel,Finset.sum_mul,usable,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : s e = x
  · simp [hs,hx,ite_mul]
  simp [hs]

theorem mem_path {p : Word β n} : p ∈ paths E R s t n ↔
    (∀ i, p i ∈ usable E R s t) ∧ ∀ i : Fin n, t (p i.castSucc) = s (p i.succ) := by
  simp only [paths,Finset.mem_filter,Fintype.mem_piFinset]

theorem sum_one (g : Word β 0 → ℂ) :
    (∑ p ∈ paths E R s t 0, g p) = ∑ e ∈ usable E R s t, g (fun _ => e) := by
  symm
  refine Finset.sum_bij' (fun e _ _ => e) (fun p _ => p 0)
    (fun e he => mem_path.mpr ⟨fun _ => he,fun i => Fin.elim0 i⟩)
    (fun p hp => (mem_path.mp hp).1 0) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  intro p _
  funext i
  exact congrArg p (by omega)

theorem sum_succ (g : Word β (n+1) → ℂ) :
    (∑ p ∈ paths E R s t (n+1), g p) =
      ∑ e ∈ usable E R s t, ∑ p ∈ paths E R s t n,
        if t e = start s p then g (Fin.cons e p) else 0 := by
  let A := ((usable E R s t) ×ˢ (paths E R s t n)).filter fun z => t z.1 = start s z.2
  have hh : (∑ z ∈ A, g (Fin.cons z.1 z.2)) =
      ∑ e ∈ usable E R s t, ∑ p ∈ paths E R s t n,
        if t e = start s p then g (Fin.cons e p) else 0 := by
    rw [Finset.sum_filter,Finset.sum_product]
  refine Eq.trans ?_ hh
  symm
  refine Finset.sum_bij' (fun z _ => Fin.cons z.1 z.2) (fun p _ => (p 0,fun i => p i.succ))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hz',ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨he,hp⟩ := Finset.mem_product.mp hz'
    obtain ⟨hi,hj⟩ := mem_path.mp hp
    refine mem_path.mpr ⟨?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using he
      | succ j => simpa using hi j
    intro i
    cases i using Fin.cases with
    | zero => simpa [start] using ha
    | succ j => simpa using hj j
  · intro p hp
    obtain ⟨hi,hj⟩ := mem_path.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi 0,mem_path.mpr
      ⟨fun i => hi i.succ,fun i => hj i.succ⟩⟩,hj 0⟩
  · intro z _
    refine Prod.ext ?_ ?_
    · simp
    funext j
    simp
  intro p _
  funext i
  cases i using Fin.cases <;> simp

end BPSW.MinorWord

#check @BPSW.MinorWord.row
#check @BPSW.MinorWord.mem_path
#check @BPSW.MinorWord.sum_one
#check @BPSW.MinorWord.sum_succ
#print axioms BPSW.MinorWord.row
#print axioms BPSW.MinorWord.mem_path
#print axioms BPSW.MinorWord.sum_one
#print axioms BPSW.MinorWord.sum_succ
