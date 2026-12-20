import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators

namespace BPSW.MinorSquareTail

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1) := by
  have hx' : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hx')
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hx'.le

private theorem sum_range_le (R k : ℕ) (hR : 0 < R) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((R : ℝ) + i + 1)^2) ≤
      1 / (R : ℝ) - 1 / ((R : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hpos : 0 < (R : ℝ) + k :=
      add_pos_of_pos_of_nonneg (by exact_mod_cast hR) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hpos]

/-- The inverse-square mass on any finite set of integers above the cutoff. -/
theorem tail {R : ℕ} (hR : 0 < R) (S : Finset ℕ) (hs : ∀ i ∈ S, R < i) :
    (∑ i ∈ S, 1 / (i : ℝ)^2) ≤ 1 / (R : ℝ) := by
  let k := S.sup id - R
  let f (i : ℕ) := R + i + 1
  have hf : Function.Injective f := by
    intro i j he
    change R + i + 1 = R + j + 1 at he
    omega
  have hsub : S ⊆ (Finset.range k).image f := by
    intro i hi
    have hmax : i ≤ S.sup id := Finset.le_sup (f := id) hi
    have hgt := hs i hi
    refine Finset.mem_image.mpr ⟨i - R - 1, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp only [k]
      omega
    · dsimp only [f]
      omega
  calc
    _ ≤ ∑ i ∈ (Finset.range k).image f, 1 / (i : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range k, 1 / ((R : ℝ) + i + 1)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => hf he)]
      simp only [f, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := (sum_range_le R k hR).trans (sub_le_self _ (by positivity))

theorem total (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) :
    (∑ i ∈ S, 1 / (i : ℝ)^2) ≤ 2 := by
  have hsub : S ⊆ insert 1 (S.erase 1) := by
    intro i hi
    by_cases he : i = 1
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he, hi⟩))
  have htail := tail (R := 1) (by decide) (S.erase 1) (by
    intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    have hpos := hs i hi
    omega)
  calc
    _ ≤ ∑ i ∈ insert 1 (S.erase 1), 1 / (i : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 1 + ∑ i ∈ S.erase 1, 1 / (i : ℝ)^2 := by
      rw [Finset.sum_insert (by simp : 1 ∉ S.erase 1)]
      simp
    _ ≤ _ := by
      simp only [Nat.cast_one, div_one] at htail
      linarith only [htail]

end BPSW.MinorSquareTail

#check @BPSW.MinorSquareTail.tail
#check @BPSW.MinorSquareTail.total
#print axioms BPSW.MinorSquareTail.tail
#print axioms BPSW.MinorSquareTail.total
