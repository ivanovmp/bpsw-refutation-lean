import BPSW.SieveScreen
import Mathlib.Tactic.FieldSimp

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.ShortMertensSharp

private theorem product_one_sub_lower (S : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1) :
    1 - (∑ p ∈ S, g p) ≤ ∏ p ∈ S, (1 - g p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hProd : (∏ q ∈ S, (1 - g q)) ≤ 1 :=
      Finset.prod_le_one (fun q hq => sub_nonneg.mpr (hS q hq).2)
        (fun q hq => sub_le_self _ (hS q hq).1)
    have hMul := mul_le_mul_of_nonneg_left hProd (h p (Finset.mem_insert_self p S)).1
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      _ = (1 - ∑ q ∈ S, g q) - g p := by ring
      _ ≤ (∏ q ∈ S, (1 - g q)) - g p := sub_le_sub_right (ih hS) _
      _ ≤ (∏ q ∈ S, (1 - g q)) - g p * (∏ q ∈ S, (1 - g q)) := by
        simpa only [mul_one] using sub_le_sub_left hMul (∏ q ∈ S, (1 - g q))
      _ = _ := by ring

private theorem local_compare {x : ℝ} (hx : 15 ≤ x) :
    1 - 7 / x ^ 2 ≤ (1 + 1 / x) ^ 2 * (1 - 2 / (x - 1)) := by
  have hX : 0 < x := by linarith
  have hX1 : 0 < x - 1 := by linarith
  have he : (1 + 1 / x) ^ 2 * (1 - 2 / (x - 1)) - (1 - 7 / x ^ 2) =
      (2 * x - 10) / (x ^ 2 * (x - 1)) := by
    field_simp [hX.ne', hX1.ne']
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (by linarith) (by positivity))

private theorem error_le_one {p : ℕ} (hp : 15 ≤ p) : 7 / (p : ℝ) ^ 2 ≤ 1 := by
  have hp' : (15 : ℝ) ≤ p := by exact_mod_cast hp
  have hP : 0 < (p : ℝ) := by linarith
  apply (div_le_iff₀ (pow_pos hP 2)).mpr
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) hp' 2
  norm_num at hh ⊢
  linarith only [hh]

private theorem reciprocal_tail (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 15) ^ 2) ≤
      1 / 14 - 1 / ((k : ℝ) + 14) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hTerm : (1 : ℝ) / ((k : ℝ) + 15) ^ 2 ≤ 1 / ((k : ℝ) + 14) - 1 / ((k : ℝ) + 15) := by
      have he : (1 : ℝ) / ((k : ℝ) + 14) - 1 / ((k : ℝ) + 15) =
          1 / (((k : ℝ) + 14) * ((k : ℝ) + 15)) := by
        field_simp
        ring
      rw [he, pow_two]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have he : (k : ℝ) + 1 + 14 = (k : ℝ) + 15 := by ring
    rw [he]
    linarith only [ih, hTerm]

private theorem error_sum (S : Finset ℕ) (z : ℕ) (h : ∀ p ∈ S, 15 ≤ p ∧ p ≤ z) :
    (∑ p ∈ S, 7 / (p : ℝ) ^ 2) ≤ 1 / 2 := by
  let k := z + 1 - 15
  let T := (Finset.range k).image (fun i => i + 15)
  have hSub : S ⊆ T := by
    intro p hp
    obtain ⟨hl, hh⟩ := h p hp
    refine Finset.mem_image.mpr ⟨p - 15, Finset.mem_range.mpr ?_, by omega⟩
    unfold k
    omega
  calc
    _ ≤ ∑ p ∈ T, 7 / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
    _ = 7 * (∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 15) ^ 2) := by
      unfold T
      rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he), Finset.mul_sum]
      simp only [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
    _ ≤ _ := by
      have hTail := reciprocal_tail k
      have hn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 14) := by positivity
      linarith only [hTail, hn]

/-- Comparison with the square of the reciprocal-prime product. The
convergent error uses only the integer cutoff 15. -/
theorem compare (S : Finset ℕ) (z : ℕ) (h : ∀ p ∈ S, 15 ≤ p ∧ p ≤ z) :
    1 ≤ 2 * (∏ p ∈ S, (1 + 1 / (p : ℝ))) ^ 2 * ShortPair.model S SieveScreen.density := by
  have hProd : (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 7 / (p : ℝ) ^ 2) := by
    have hh := product_one_sub_lower S (fun p => 7 / (p : ℝ) ^ 2)
      (fun p hp => ⟨by positivity, error_le_one (h p hp).1⟩)
    exact le_trans (by linarith only [error_sum S z h]) hh
  have hLocal : (∏ p ∈ S, (1 - 7 / (p : ℝ) ^ 2)) ≤
      ∏ p ∈ S, (1 + 1 / (p : ℝ)) ^ 2 * (1 - SieveScreen.density p) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact sub_nonneg.mpr (error_le_one (h p hp).1)
    · intro p hp
      exact local_compare (by exact_mod_cast (h p hp).1)
  calc
    1 = 2 * (1 / 2 : ℝ) := by norm_num
    _ ≤ 2 * (∏ p ∈ S, (1 + 1 / (p : ℝ)) ^ 2 * (1 - SieveScreen.density p)) :=
      mul_le_mul_of_nonneg_left (hProd.trans hLocal) (by norm_num)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, ShortPair.model, mul_assoc]

end BPSW.ShortMertensSharp

#check @BPSW.ShortMertensSharp.compare
#print axioms BPSW.ShortMertensSharp.compare
