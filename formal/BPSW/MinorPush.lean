import BPSW.MinorAction

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPush


open BPSW.MinorAction
open scoped ComplexConjugate
variable {α β : Type} (R : Finset β) (s t : β → α) (a : β → ℂ)

noncomputable def kernel (x y : α) : ℂ :=
  ∑ e ∈ R, if s e = x ∧ t e = y then a e else 0

theorem expand (E : Finset α) (w : ℝ) (f g : α → ℂ) :
    form E w f (act E (kernel R s t a) g) =
      ∑ e ∈ R, if s e ∈ E ∧ t e ∈ E then (w:ℂ)*conj (f (s e))*a e*g (t e) else 0 := by
  simp only [form,act,kernel,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (t:=R)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : s e ∈ E
  · rw [Finset.sum_eq_single_of_mem (s e) hs]
    · by_cases ht : t e ∈ E
      · rw [Finset.sum_eq_single_of_mem (t e) ht]
        · simp [hs,ht]; ring
        intro y _ hne
        simp [Ne.symm hne]
      rw [if_neg (fun h => ht h.2)]
      exact Finset.sum_eq_zero fun y hy => by
        have hn : t e ≠ y := by rintro rfl; contradiction
        simp [hn]
    intro x _ hne
    simp [Ne.symm hne]
  rw [if_neg (fun h => hs h.1)]
  exact Finset.sum_eq_zero fun x hx => by
    have hn : s e ≠ x := by rintro rfl; contradiction
    simp [hn]

theorem adjoint (E : Finset α) (r : β → β) (hr : ∀ e ∈ R, r e ∈ R)
    (hi : ∀ e ∈ R, r (r e) = e)
    (hs : ∀ e ∈ R, s (r e) = t e) (ht : ∀ e ∈ R, t (r e) = s e)
    (ha : ∀ e ∈ R, conj (a e) = a (r e)) : MinorAction.Symm E (kernel R s t a) := by
  intro x _ y _
  rw [kernel,kernel,map_sum]
  refine Finset.sum_bij' (fun e _ => r e) (fun e _ => r e) hr hr hi hi ?_
  intro e he
  simp only [hs e he,ht e he,and_comm]
  split <;> first | exact ha e he | exact map_zero _

theorem edge {x y : α} (hk : kernel R s t a x y ≠ 0) : ∃ e ∈ R, s e = x ∧ t e = y := by
  obtain ⟨e,he,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact ⟨e,he,by by_contra hh; simp [hh] at hne⟩

end BPSW.MinorPush

#check @BPSW.MinorPush.expand
#check @BPSW.MinorPush.adjoint
#check @BPSW.MinorPush.edge
#print axioms BPSW.MinorPush.expand
#print axioms BPSW.MinorPush.adjoint
#print axioms BPSW.MinorPush.edge
