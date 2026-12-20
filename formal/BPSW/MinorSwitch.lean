import BPSW.MinorVisits

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSwitch


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned BPSW.MinorPaired BPSW.MinorVisits

theorem swap {γ : Type} (G : Finset γ) (D : γ → Finset α)
    (hd : ∀ g ∈ G, D g ⊆ E) (R : Finset β) (s t : β → α) (f : α → Prop)
    (n : ℕ) (A : Word β n × Word β n → ℂ) :
    (∑ g ∈ G, ∑ z ∈ pinned (D g) R s t f n, A z) =
    ∑ z ∈ pinned E R s t f n, ((G.filter fun g => visits s t z ⊆ D g).card:ℂ) * A z := by
  calc
    _ = ∑ g ∈ G, ∑ z ∈ pinned E R s t f n, if visits s t z ⊆ D g then A z else 0 := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [MinorVisits.restrict (hd g hg),Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

end BPSW.MinorSwitch

#check @BPSW.MinorSwitch.swap
#print axioms BPSW.MinorSwitch.swap
