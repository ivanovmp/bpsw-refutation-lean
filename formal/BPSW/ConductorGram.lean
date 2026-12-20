import BPSW.MasterDiagonal

set_option Elab.async false
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ConductorGram

variable {α β : Type*}

private theorem gram (S : Finset α) (T : Finset β) (f : α → β → ℂ) (c : α → ℂ) :
    (↑(∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, c a * conj (c b) * ∑ i ∈ T, f a i * conj (f b i) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A row has diagonal energy at most the number of observations. If every
distinct pair has correlation at most D, this controls every phased sum. -/
theorem energy_le (S : Finset α) (T : Finset β) (f : α → β → ℂ) (c : α → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (hc : ∀ a ∈ S, ‖c a‖ ≤ 1)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ‖∑ i ∈ T, f a i * conj (f b i)‖ ≤ D) :
    (∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2) ≤
      (S.card : ℝ) * (T.card + S.card * D) := by
  have c1 (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u * conj v‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul hu hv (norm_nonneg _) zero_le_one
  have hnon : 0 ≤ ∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hnon, ← Complex.norm_real, gram]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ S, ((if b = a then (T.card : ℝ) else 0) + D) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (c1 _ _ (hc a ha) (hc b hb))).trans ?_
      by_cases h : a = b
      · subst b
        rw [if_pos rfl]
        refine le_add_of_le_of_nonneg ?_ hD
        refine (norm_sum_le _ _).trans ?_
        simpa using Finset.sum_le_sum (s := T)
          (fun i hi => c1 _ _ (hf a ha i hi) (hf a ha i hi))
      · rw [if_neg (Ne.symm h), zero_add]
        exact hpair a ha b hb h
    _ = _ := by simp [Finset.sum_add_distrib, ha]

end BPSW.ConductorGram

#check @BPSW.ConductorGram.energy_le
#print axioms BPSW.ConductorGram.energy_le
