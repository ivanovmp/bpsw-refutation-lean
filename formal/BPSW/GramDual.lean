import BPSW.SignalMatrix

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramDual


open scoped ComplexConjugate

theorem bound {α β : Type} (E : Finset α) (I : Finset β) (F : α → β → ℂ)
    (a : β → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ i ∈ E, (∑ j ∈ E, ‖∑ v ∈ I, F i v * conj (F j v)‖) ≤ R) :
    (∑ i ∈ E, ‖∑ v ∈ I, a v * F i v‖^2) ≤ R * ∑ v ∈ I, ‖a v‖^2 := by
  let c (i : α) := conj (∑ v ∈ I, a v * F i v)
  let d (v : β) := ∑ i ∈ E, c i * F i v
  let H (i j : α) := ∑ v ∈ I, F i v * conj (F j v)
  let S := ∑ i ∈ E, ‖∑ v ∈ I, a v * F i v‖^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (i j : α) : H i j = conj (H j i) := by
    simp only [H,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hD : (∑ v ∈ I, ‖d v‖^2) ≤ R*S := by
    refine (le_abs_self _).trans ?_
    unfold d
    rw [← Real.norm_eq_abs,← Complex.norm_real,SignalMatrix.energy]
    refine (SignalMatrix.schur E c H (fun i _ j _ => by rw [he i j,Complex.norm_conj]) hr).trans_eq ?_
    simp only [c,Complex.norm_conj,S]
  have hid : (S:ℂ) = ∑ v ∈ I, a v * d v := by
    simp only [S,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    simp only [d,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ v ∈ I, a v * F i v) * c i = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  have ht : S ≤ ∑ v ∈ I, ‖a v‖ * ‖d v‖ := by
    conv_lhs => rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real,hid]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  have hu : S^2 ≤ (∑ v ∈ I, ‖a v‖^2) * (R*S) :=
    (pow_le_pow_left₀ hs ht 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq I (fun v => ‖a v‖) (fun v => ‖d v‖)).trans
        (mul_le_mul_of_nonneg_left hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rcases hs.eq_or_lt with hz | hp
  · exact hz.ge.trans (mul_nonneg hR (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  change S*S ≤ R*(∑ v ∈ I, ‖a v‖^2)*S
  rw [← pow_two]
  exact hu.trans_eq (by ring)

end BPSW.GramDual

#check @BPSW.GramDual.bound
#print axioms BPSW.GramDual.bound
