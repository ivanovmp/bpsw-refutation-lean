import BPSW.ConductorGram

set_option Elab.async false

open scoped BigOperators ComplexConjugate

namespace BPSW.ArcLower

private theorem norm_pow_sub_one_le (u : ℂ) (hu : ‖u‖ = 1) (j : ℕ) :
    ‖u ^ j - 1‖ ≤ (j : ℝ) * ‖u - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show u ^ j.succ - 1 = (u ^ j - 1) * u + (u - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖(u ^ j - 1) * u‖ + ‖u - 1‖ := norm_add_le _ _
      _ = ‖u ^ j - 1‖ + ‖u - 1‖ := by rw [norm_mul, hu, mul_one]
      _ ≤ (j : ℝ) * ‖u - 1‖ + ‖u - 1‖ := add_le_add_left ih _
      _ = (j.succ : ℝ) * ‖u - 1‖ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- At distance at most 1/(10q) from the centre, the squared geometric
sum is at least half the square of its length. -/
theorem lower {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {q : ℕ}
    (hnear : (q : ℝ) * ‖z - w‖ ≤ 1 / 10) :
    (q : ℝ) ^ 2 / 2 ≤ ‖∑ j ∈ Finset.range q, conj w ^ j * z ^ j‖ ^ 2 := by
  let u := conj w * z
  have hu : ‖u‖ = 1 := by
    change ‖conj w * z‖ = 1
    rw [norm_mul, Complex.norm_conj, hz, hw, one_mul]
  have hwOne : conj w * w = 1 := by simp [Complex.conj_mul', hw]
  have hDist : ‖u - 1‖ = ‖z - w‖ := by
    change ‖conj w * z - 1‖ = _
    rw [← hwOne, ← mul_sub, norm_mul, Complex.norm_conj, hw, one_mul]
  have hTerm (j : ℕ) (hj : j ∈ Finset.range q) : ‖u ^ j - 1‖ ≤ 1 / 10 := by
    have hjq : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [← hDist] at hnear
    exact (norm_pow_sub_one_le u hu j).trans
      ((mul_le_mul_of_nonneg_right hjq (norm_nonneg _)).trans hnear)
  let S : ℂ := ∑ j ∈ Finset.range q, u ^ j
  have hError : ‖S - (q : ℂ)‖ ≤ (q : ℝ) * (1 / 10) := by
    change ‖(∑ j ∈ Finset.range q, u ^ j) - (q : ℂ)‖ ≤ _
    rw [show (q : ℂ) = ∑ _j ∈ Finset.range q, (1 : ℂ) by simp, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range q, ‖u ^ j - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (1 / 10 : ℝ) := Finset.sum_le_sum hTerm
      _ = _ := by simp
  have hTriangle := norm_add_le S ((q : ℂ) - S)
  rw [show S + ((q : ℂ) - S) = (q : ℂ) by ring, Complex.norm_natCast, norm_sub_rev] at hTriangle
  have hLower : (9 / 10 : ℝ) * q ≤ ‖S‖ := by linarith only [hError, hTriangle]
  simp_rw [← mul_pow]
  change (q : ℝ) ^ 2 / 2 ≤ ‖S‖ ^ 2
  calc
    _ ≤ ((9 / 10 : ℝ) * q) ^ 2 := by nlinarith only [sq_nonneg (q : ℝ)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hLower 2

/-- On the unit circle, a conjugated power cancels the matching
part of a larger power. -/
theorem power_pair (z : ℂ) (hz : ‖z‖ = 1) {i j : ℕ} (hij : j ≤ i) :
    z ^ i * conj (z ^ j) = z ^ (i - j) := by
  have hOne : z ^ j * conj (z ^ j) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz]
    simp
  calc
    _ = z ^ (i - j) * (z ^ j * conj (z ^ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
    _ = _ := by rw [hOne, mul_one]

end BPSW.ArcLower

#check @BPSW.ArcLower.lower
#check @BPSW.ArcLower.power_pair
#print axioms BPSW.ArcLower.lower
#print axioms BPSW.ArcLower.power_pair
