import BPSW.MinorIdealSum
import BPSW.MinorSwitch

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorIdealMean


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPaired BPSW.MinorPinned BPSW.MinorVisits BPSW.MinorIdealSum

theorem average {γ : Type} (G : Finset γ) (D : γ → Finset α)
    (hd : ∀ g ∈ G, D g ⊆ E) (R : Finset β) (s t : β → α) (f : α → Prop)
    (n : ℕ) (k : β → ℂ) (w m : ℝ) :
    (∑ z ∈ pinned E R s t f n,
      (((((G.filter fun g => visits s t z ⊆ D g).card : ℝ) / m) : ℝ) : ℂ) * amplitude w k z) =
    (((∑ g ∈ G, power (D g) R s t f k w (n+1)) / m : ℝ) : ℂ) := by
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  simp_rw [MinorIdealSum.expand]
  rw [MinorSwitch.swap G D hd,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_div,Complex.ofReal_natCast,div_eq_mul_inv,mul_right_comm]

theorem small {γ δ : Type} (G : Finset γ) (O : Finset δ) (F : γ × δ → ℝ)
    {x y : ℝ} (hx : 0 < x) (ho : O.Nonempty) (hg : (G.card:ℝ) = 15*x)
    (hf : ∀ g ∈ G ×ˢ O, 0 ≤ F g)
    (h : ∀ a ∈ G, (∑ b ∈ O, F (a,b))*y ≤ O.card) :
    ‖(((∑ g ∈ G ×ˢ O, F g) / (x*O.card) : ℝ) : ℂ)‖*y ≤ 15 := by
  have hp : 0 < (O.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ho
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg hf)
    (mul_pos hx hp).le),div_mul_eq_mul_div,div_le_iff₀ (mul_pos hx hp),Finset.sum_product,
    Finset.sum_mul,← mul_assoc,← hg,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum h

end BPSW.MinorIdealMean

#check @BPSW.MinorIdealMean.average
#check @BPSW.MinorIdealMean.small
#print axioms BPSW.MinorIdealMean.average
#print axioms BPSW.MinorIdealMean.small
