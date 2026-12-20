import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.Order.Chebyshev

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.SieveGram

variable {α β : Type*}

private theorem gram (S : Finset α) (T : Finset β) (f : α → β → ℂ) (w : β → ℝ) (c : α → ℂ) :
    (↑(∑ i ∈ T, w i * ‖∑ a ∈ S, c a * f a i‖ ^ 2) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, c a * conj (c b) * ∑ i ∈ T, (w i : ℂ) * (f a i * conj (f b i)) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {S : Finset α} {T A : Finset β} {f : α → β → ℂ}
  {w : β → ℝ} {D H : ℝ}

theorem energy (hw : ∀ i ∈ T, 0 ≤ w i) (hD : 0 ≤ D)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ‖∑ i ∈ T, (w i : ℂ) * (f a i * conj (f b i))‖ ≤ D) (c : α → ℂ) :
    (∑ i ∈ T, w i * ‖∑ a ∈ S, c a * f a i‖ ^ 2) ≤
      ((∑ i ∈ T, w i) + S.card * D) * ∑ a ∈ S, ‖c a‖^2 := by
  let W := ∑ i ∈ T, w i
  have hn : 0 ≤ ∑ i ∈ T, w i * ‖∑ a ∈ S, c a * f a i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, gram]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((if b = a then W * ‖c a‖^2 else 0) +
        D * ‖c a‖ * ‖c b‖) := by
      refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun b hb => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      by_cases h : a = b
      · subst b
        rw [if_pos rfl]
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [pow_two, mul_comm W]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi), norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (hw i hi)
          (mul_le_one₀ (hf a ha i hi) (norm_nonneg _) (hf a ha i hi))
      · rw [if_neg (Ne.symm h), zero_add, mul_assoc D, mul_comm D]
        exact mul_le_mul_of_nonneg_left (hpair a ha b hb h) (by positivity)
    _ = W * (∑ a ∈ S, ‖c a‖^2) + D * (∑ a ∈ S, ‖c a‖)^2 := by
      have hh (a) (ha : a ∈ S) :
          (∑ b ∈ S, ((if b = a then W * ‖c a‖^2 else 0) + D * ‖c a‖ * ‖c b‖)) =
          W * ‖c a‖^2 + D * ‖c a‖ * ∑ b ∈ S, ‖c b‖ := by
        simp [Finset.sum_add_distrib, ha, Finset.mul_sum]
      rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [add_mul, mul_comm (S.card : ℝ) D, mul_assoc D]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hD)

/-- Weighted duality allows arbitrary restrictions on the coefficient side. -/
theorem dual (hw : ∀ i ∈ T, 0 ≤ w i) (hD : 0 ≤ D)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ‖∑ i ∈ T, (w i : ℂ) * (f a i * conj (f b i))‖ ≤ D)
    (hH : 0 < H) (h : (∑ i ∈ T, w i) + S.card * D ≤ H)
    (hA : A ⊆ T) (x : β → ℂ) :
    (∑ a ∈ S, ‖∑ i ∈ A, (w i : ℂ) * x i * f a i‖ ^ 2) ≤
      H * ∑ i ∈ A, w i * ‖x i‖ ^ 2 := by
  let z (a : α) := ∑ i ∈ A, (w i : ℂ) * x i * f a i
  let c (a : α) := conj (z a)
  let y (i : β) := ∑ a ∈ S, c a * f a i
  let B := ∑ a ∈ S, ‖z a‖^2
  have hn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : (∑ i ∈ A, w i * ‖y i‖ ^ 2) ≤ H * B := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hA (fun i hi _ =>
      mul_nonneg (hw i hi) (sq_nonneg _))).trans ((energy hw hD hf hpair c).trans ?_)
    simpa only [c, Complex.norm_conj] using mul_le_mul_of_nonneg_right h hn
  have hz : (B : ℂ) = ∑ i ∈ A, (w i : ℂ) * x i * y i := by
    unfold B
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change (∑ a ∈ S, z a * c a) = _
    simp only [y, Finset.mul_sum]
    rw [Finset.sum_comm (s := A)]
    apply Finset.sum_congr rfl
    intro a _
    unfold z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have he : B ≤ ∑ i ∈ A, w i * ‖x i‖ * ‖y i‖ := by
    rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, hz]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i (hA hi))]
  have hh : 2*H*B ≤ H^2 * (∑ i ∈ A, w i * ‖x i‖^2) + H*B := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*H)).trans
      (le_trans ?_ (add_le_add le_rfl hy))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    nlinarith only [mul_nonneg (hw i (hA hi)) (sq_nonneg (H * ‖x i‖ - ‖y i‖))]
  change B ≤ _
  apply le_of_mul_le_mul_left _ hH
  linarith only [hh]

end BPSW.SieveGram

#check @BPSW.SieveGram.energy
#check @BPSW.SieveGram.dual
#print axioms BPSW.SieveGram.energy
#print axioms BPSW.SieveGram.dual
