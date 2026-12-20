import BPSW.MinorPinned

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorWeight


open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned BPSW.MinorPaired

private theorem sizes (E : Finset α) (R : Finset β) (s t : β → α) (n : ℕ) :
    (paths E R s t n).card ≤ R.card^(n+1) := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_filter_le _ _) _

private theorem path_weight {k : β → ℂ} {C : ℝ}
    (hk : ∀ e ∈ R, ‖k e‖ ≤ C) {p : Word β n} (hp : p ∈ paths E R s t n) :
    ‖coeff k p‖ ≤ C^(n+1) := by
  rw [coeff,norm_prod]
  calc
    _ ≤ ∏ _i : Fin (n+1), C := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => hk _ (Finset.mem_filter.mp ((mem_path.mp hp).1 i)).1)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem sum_le (E : Finset α) (s t : β → α) (G : α → Prop) (n : ℕ)
    {w C : ℝ} {k : β → ℂ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hc : 0 ≤ C) (hk : ∀ e ∈ R, ‖k e‖ ≤ C) :
    (∑ z ∈ pinned E R s t G n, ‖amplitude w k z‖) ≤
      ((R.card:ℝ)*C)^(2*(n+1)) := by
  have ht := sizes E R s t n
  have hp : (pinned E R s t G n).card ≤ R.card^(2*(n+1)) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product,two_mul,pow_add]
    exact Nat.mul_le_mul ht ht
  calc
    _ ≤ ∑ _z ∈ pinned E R s t G n, C^(2*(n+1)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hl,hr,_⟩ := mem.mp hz
      rw [amplitude,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw,
        Complex.norm_conj,two_mul,pow_add]
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hw').trans
        (path_weight hk hl)) (path_weight hk hr) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)

end BPSW.MinorWeight

#check @BPSW.MinorWeight.sum_le
#print axioms BPSW.MinorWeight.sum_le
