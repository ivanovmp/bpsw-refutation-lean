import BPSW.MinorPath
import BPSW.MinorReturn

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPaired


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPath BPSW.MinorNear BPSW.MinorSupport BPSW.MinorReturn

noncomputable def pairs (E : Finset α) (R : Finset β) (s t : β → α) (P : α → Pos)
    (n : ℕ) :=
  ((paths E R s t n) ×ˢ (paths E R s t n)).filter fun z =>
    start s z.1 = start s z.2 ∧ P (stop t z.1) = P (stop t z.2)

noncomputable def amplitude (w : ℝ) (k : β → ℂ) (z : Word β n × Word β n) :=
  (w:ℂ)*conj (coeff k z.1)*coeff k z.2

theorem sum_square [DecidableEq α] (A : Finset α) (B : Finset β) (w : ℝ) (a : β → ℂ)
    (d : β → α) (hd : ∀ p ∈ B, d p ∈ A) :
    (∑ x ∈ A, (w:ℂ)*↑(‖∑ p ∈ B, if d p = x then a p else 0‖^2:ℝ)) =
    ∑ p ∈ B ×ˢ B, if d p.1 = d p.2 then (w:ℂ)*conj (a p.1)*a p.2 else 0 := by
  simp only [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul,Finset.mul_sum]
  simp_rw [← Finset.sum_product' (s:=B) (t:=B)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single_of_mem (d p.2) (hd _ (Finset.mem_product.mp hp).2)]
  · by_cases he : d p.1 = d p.2 <;> simp [he]
    ring
  intro y _ hne
  simp [hne.symm]

theorem moment_eq (E : Finset α) (R : Finset β) (s t : β → α) (P : α → Pos)
    (w : ℝ) (k : β → ℂ) (n : ℕ) :
    (moment E (kernel R s t k) P w (n+1) : ℂ) =
    ∑ z ∈ pairs E R s t P n, amplitude w k z := by
  let d (p : Word β n) := (P (stop t p),start s p)
  have he (p : Word β n) (hp : p ∈ paths E R s t n) :
      d p ∈ E.image P ×ˢ E :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem P (stop_mem hp),start_mem hp⟩
  refine Eq.trans ?_ ((sum_square _ _ w (coeff k) d he).trans ?_)
  · simp only [moment,energy,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x hx => ?_
    rw [MinorPath.iterate k _ n hx]
    have hh (u : Word β n) :
        (if start s u = x then coeff k u*fibre P p (stop t u) else 0) =
        if d u = (p,x) then coeff k u else 0 := by
      by_cases hs : start s u = x <;> by_cases ht : P (stop t u) = p <;>
        simp [d,hs,ht,fibre]
    simp_rw [hh]
  rw [pairs,Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by simp only [d,Prod.mk.injEq,and_comm,amplitude]

end BPSW.MinorPaired

#check @BPSW.MinorPaired.sum_square
#check @BPSW.MinorPaired.moment_eq
#print axioms BPSW.MinorPaired.sum_square
#print axioms BPSW.MinorPaired.moment_eq
