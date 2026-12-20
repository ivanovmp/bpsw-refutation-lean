import BPSW.OldHit
import Mathlib.GroupTheory.OrderOfElement

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldPower

open OldQuotient

variable {ι V D R : Type*} [CommGroup V] [CommGroup D] [CommGroup R]

private theorem pow_bound (z : ℂ) (hz : ‖z‖ = 1) (E : ℕ) :
    ‖1 - z^E‖ ≤ (E : ℝ) * ‖1-z‖ := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    calc
      _ = ‖(1-z) + z * (1-z^E)‖ := by congr 1; ring
      _ ≤ ‖1-z‖ + ‖z * (1-z^E)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hz, one_mul]; exact add_le_add le_rfl ih

variable [Fintype V]

theorem power_error (S : Finset ι) (u : ι → V) (χ : AddChar (Additive V) ℂ) (E : ℕ) :
    (∑ i ∈ S, ‖1 - (χ ^ E) (Additive.ofMul (u i))‖ ^ 2) ≤
      (E : ℝ) ^ 2 * ∑ i ∈ S, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [AddChar.pow_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (pow_bound _ (χ.norm_apply _) E) _

/-- The extra character necessarily has order above the cutoff. The
preimage hypothesis is on the kernel of the actual quotient map. -/
theorem rough_order [Fintype R] (S : Finset ι) (u : ι → V) (π : V →* D) (inc : R →* V)
    (K : Set V) (E M : ℕ) (e : ℝ)
    (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E)
    (hpre : ∀ x : V, π x = 1 → ∃ z ∈ K, z ^ E = x)
    (hpure : ∀ ψ : AddChar (Additive V) ℂ, pull inc ψ = 1 →
      (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i))‖ ^ 2) ≤ (E : ℝ)^2 * e →
      ∀ z ∈ K, ψ (Additive.ofMul z) = 1)
    (χ : AddChar (Additive V) ℂ)
    (hχ : (∑ i ∈ S, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2) < e)
    (hker : ∃ x : V, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1) :
    M < orderOf (pull inc χ) := by
  obtain ⟨x, hx, hn⟩ := hker
  obtain ⟨z, hz, rfl⟩ := hpre x hx
  by_contra! hsmall
  have hd : orderOf (pull inc χ) ∣ E :=
    hm _ (orderOf_pos (pull inc χ)) hsmall
  have hp : pull inc (χ ^ E) = 1 := by
    have hh := orderOf_dvd_iff_pow_eq_one.mp hd
    exact (show pull inc (χ ^ E) = (pull inc χ) ^ E by
      apply DFunLike.ext; intro y; rfl).trans hh
  have he := (power_error S u χ E).trans
    (mul_le_mul_of_nonneg_left hχ.le (sq_nonneg _))
  have hone := hpure _ hp he z hz
  rw [AddChar.pow_apply] at hone
  apply hn
  exact (map_pow χ.toMonoidHom z E).trans hone

end BPSW.OldPower

#check @BPSW.OldPower.power_error
#print axioms BPSW.OldPower.power_error
#check @BPSW.OldPower.rough_order
#print axioms BPSW.OldPower.rough_order
