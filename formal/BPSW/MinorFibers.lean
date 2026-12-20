import BPSW.MinorOrbit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFibers


variable {α β Ω : Type} [Fintype Ω] {A : Finset α} {X : Finset β}
    {p : α → β} {c : α → ℝ} {C : ℝ}
open BPSW.MinorOrbit

theorem weighted (hp : ∀ a ∈ A, p a ∈ X)
    (hc : ∀ x ∈ X, (∑ a ∈ A.filter (fun a => p a = x), c a) ≤ C)
    (g : β → ℝ) (hg : ∀ x ∈ X, 0 ≤ g x) :
    (∑ a ∈ A, c a*g (p a)) ≤ C*∑ x ∈ X, g x := by
  rw [← Finset.sum_fiberwise_of_maps_to hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hc x hx) (hg x hx))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

theorem gated (hp : ∀ a ∈ A, p a ∈ X)
    (H : α → Ω → Prop)
    (hc : ∀ x ∈ X, ∀ w, (∑ a ∈ A.filter (fun a => p a = x),
      if H a w then c a else 0) ≤ C)
    (g : β → Ω → ℂ) :
    (∑ a ∈ A, c a * sqNorm (fun w => if H a w then g (p a) w else 0)) ≤
      C*∑ x ∈ X, sqNorm (g x) := by
  simp only [sqNorm,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=X)]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum _ _ C]
  refine le_trans (le_of_eq ?_) (weighted hp (fun x hx => hc x hx w)
    (fun x => ‖g x w‖^2) (fun _ _ => sq_nonneg _))
  exact Finset.sum_congr rfl fun a _ => by by_cases h : H a w <;> simp [h]

end BPSW.MinorFibers

#check @BPSW.MinorFibers.weighted
#check @BPSW.MinorFibers.gated
#print axioms BPSW.MinorFibers.weighted
#print axioms BPSW.MinorFibers.gated
