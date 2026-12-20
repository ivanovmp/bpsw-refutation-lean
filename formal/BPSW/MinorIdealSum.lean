import BPSW.MinorPinned

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorIdealSum


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPath BPSW.MinorPaired BPSW.MinorPinned

noncomputable def startVec (G : α → Prop) (x : α) : ℂ := if G x then 1 else 0

noncomputable def power (E : Finset α) (R : Finset β) (s t : β → α)
    (G : α → Prop) (k : β → ℂ) (w : ℝ) (q : ℕ) :=
  energy E w ((act E (kernel R s t k))^[q] (startVec G))

theorem expand (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (k : β → ℂ) (w : ℝ) (n : ℕ) :
    (power E R s t G k w (n+1):ℂ) =
      ∑ z ∈ pinned E R s t G n, amplitude w k z := by
  let out (p : Word β n) := coeff k p * startVec G (stop t p)
  have hh := sum_square E (paths E R s t n) w out (start s) (fun _ hp => start_mem hp)
  refine Eq.trans ?_ (hh.trans ?_)
  · simp only [power,energy,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MinorPath.iterate k _ n hx]
  rw [pinned,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : G (stop t z.1) <;> by_cases h' : G (stop t z.2) <;>
    simp [amplitude,out,startVec,h,h']

end BPSW.MinorIdealSum

#check @BPSW.MinorIdealSum.expand
#print axioms BPSW.MinorIdealSum.expand
