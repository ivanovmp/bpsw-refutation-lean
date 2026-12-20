import BPSW.MinorWord

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPath


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}
open BPSW.MinorWord

theorem start_mem {p : Word β n} (hp : p ∈ paths E R s t n) : start s p ∈ E :=
  (Finset.mem_filter.mp ((mem_path.mp hp).1 0)).2.1

theorem stop_mem {p : Word β n} (hp : p ∈ paths E R s t n) : stop t p ∈ E :=
  (Finset.mem_filter.mp ((mem_path.mp hp).1 (Fin.last n))).2.2

theorem iterate (k : β → ℂ) (f : α → ℂ) (n : ℕ) {x : α} (hx : x ∈ E) :
    (act E (kernel R s t k))^[n+1] f x =
    ∑ p ∈ paths E R s t n, if start s p = x then coeff k p * f (stop t p) else 0 := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_one,row k f hx,sum_one]
    simp [start,stop,coeff]
  | succ n ih =>
    rw [Function.iterate_succ_apply',row _ _ hx,sum_succ]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [ih (Finset.mem_filter.mp he).2.2]
    by_cases hs : s e = x
    · rw [if_pos hs,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases ht : t e = start s p
      · rw [if_pos ht,if_pos ht.symm]
        simp [start,stop,coeff,Fin.prod_univ_succ,hs,mul_assoc]
      rw [if_neg ht,if_neg (Ne.symm ht),mul_zero]
    simp [start,hs]

end BPSW.MinorPath

#check @BPSW.MinorPath.start_mem
#check @BPSW.MinorPath.stop_mem
#check @BPSW.MinorPath.iterate
#print axioms BPSW.MinorPath.start_mem
#print axioms BPSW.MinorPath.stop_mem
#print axioms BPSW.MinorPath.iterate
