import BPSW.WordGap

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterAverage BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.MixMarkov

variable {α β κ : Type*} {M : Finset β} {p : β → ℝ}

/-- Bound a union using only a finite list of potential witnesses. -/
theorem union (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset κ)
    (event : Finset β → Prop) (E : κ → Finset β → Prop)
    (h : ∀ a ∈ M.powerset, event a → ∃ j ∈ I, E j a)
    {t : ℝ} (ht : ∀ j ∈ I, chance M p (E j) ≤ t) :
    chance M p event ≤ I.card * t := by
  let f (a : Finset β) (j : κ) := if E j a then bernoulliWeight M p a else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ j ∈ I, f a j := by
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun a ha => ?_
      have hn (j) (_ : j ∈ I) : 0 ≤ f a j := ite_nonneg (positive hp a ha) le_rfl
      split
      · next he =>
          obtain ⟨j,hj,hE⟩ := h a ha he
          exact (show bernoulliWeight M p a = f a j from (if_pos hE).symm).trans_le
            (Finset.single_le_sum hn hj)
      · exact Finset.sum_nonneg hn
    _ = ∑ j ∈ I, chance M p (E j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _j ∈ I, t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- At threshold one this excludes all pairs. Other thresholds allow
a small layer of pairs without any independence assumption. -/
theorem count (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (U : Finset α)
    (D : Finset β → Finset α)
    (hs : ∀ a ∈ M.powerset, D a ⊆ U)
    {t : ℝ} (ht : ∀ x ∈ U, chance M p (fun a => x ∈ D a) ≤ t)
    {T : ℝ} (hT : 0 < T) :
    chance M p (fun a => T ≤ (D a).card) ≤ U.card * t / T := by
  let event := fun a => T ≤ ((D a).card : ℝ)
  let f (a : Finset β) (x : α) := if x ∈ D a then bernoulliWeight M p a else 0
  change chance M p event ≤ _
  rw [le_div_iff₀ hT]
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ x ∈ U, f a x := by
      unfold chance
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have he : U.filter (fun x => x ∈ D a) = D a := by
        ext x
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => hs a ha h)
      unfold f
      rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_comm]
      split
      · next h => exact mul_le_mul_of_nonneg_right h (positive hp a ha)
      · rw [mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (positive hp a ha)
    _ = ∑ x ∈ U, chance M p (fun a => x ∈ D a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : x ∈ D a <;> simp [f,h]
    _ ≤ ∑ _x ∈ U, t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end BPSW.MixMarkov

#check @BPSW.MixMarkov.union
#check @BPSW.MixMarkov.count
#print axioms BPSW.MixMarkov.union
#print axioms BPSW.MixMarkov.count
