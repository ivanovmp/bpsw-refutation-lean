import BPSW.SieveInput

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical

namespace BPSW.SieveWindowNorm

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hxp : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hxp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

private theorem reciprocal_tail (z k : ℕ) (hz : 0 < z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z : ℝ) + i + 1) ^ 2) ≤
      1 / (z : ℝ) - 1 / ((z : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hPos : 0 < (z : ℝ) + k := by
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hPos]

/-- The nonzero weights above the cutoff have bounded squared sum. -/
theorem bound (T : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ) (hY : 0 < Y) (L : ℝ)
    (h : ∀ a ∈ T, w a ≠ 0 → Y < a ∧ |w a| ≤ L / (a : ℝ)) :
    (∑ a ∈ T, (w a)^2) ≤ L^2 / (Y : ℝ) := by
  let U := T.filter fun a => w a ≠ 0
  let k := T.sup id - Y
  let f (i : ℕ) := Y + i + 1
  have hf : Function.Injective f := by
    intro i j he
    change Y + i + 1 = Y + j + 1 at he
    omega
  have hsub : U ⊆ (Finset.range k).image f := by
    intro a ha
    obtain ⟨haT, hn⟩ := Finset.mem_filter.mp ha
    have haY := (h a haT hn).1
    have haMax : a ≤ T.sup id := Finset.le_sup (f := id) haT
    refine Finset.mem_image.mpr ⟨a - Y - 1, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp [k]
      omega
    · dsimp [f]
      omega
  calc
    _ = ∑ a ∈ U, (w a)^2 := by
      dsimp only [U]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hw : w a = 0 <;> simp [hw]
    _ ≤ ∑ a ∈ U, L^2 * (1 / (a : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haT, hn⟩ := Finset.mem_filter.mp ha
      have hh := pow_le_pow_left₀ (abs_nonneg (w a)) (h a haT hn).2 2
      rw [sq_abs, div_pow] at hh
      simpa only [mul_one_div] using hh
    _ ≤ ∑ a ∈ (Finset.range k).image f, L^2 * (1 / (a : ℝ)^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = L^2 * ∑ i ∈ Finset.range k, 1 / ((Y : ℝ) + i + 1)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => hf he), Finset.mul_sum]
      simp only [f, Nat.cast_add, Nat.cast_one]
    _ ≤ L^2 * (1 / (Y : ℝ)) := by
      have ht := (reciprocal_tail Y k hY).trans
        (sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) / ((Y : ℝ) + k)))
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := mul_one_div _ _

end BPSW.SieveWindowNorm

#check @BPSW.SieveWindowNorm.bound
#print axioms BPSW.SieveWindowNorm.bound
