import BPSW.SignalHarmonic
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.PerronHalf

theorem bound (N y : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, 1 / |((y:ℝ)+1/2)-n|) ≤ 4*(1+Real.log (2*N+2*y+2:ℕ)) := by
  let I := Finset.Icc 1 N
  let c := 2*y+1
  let X := 2*N+2*y+2
  let S := I.image (fun n : ℕ => 2*n)
  let E := insert c S
  let w (n : ℕ) : ℝ := 1 / |(c:ℝ)-n|
  have hE : E ⊆ Finset.Icc 1 X := by
    intro n hn
    rcases Finset.mem_insert.mp hn with h | h
    · subst n
      apply Finset.mem_Icc.mpr
      dsimp [c, X]
      omega
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.mem_Icc.mp hr
      apply Finset.mem_Icc.mpr
      dsimp [X]
      omega
  have hc : c ∈ E := Finset.mem_insert_self _ _
  have hH : (∑ n ∈ E, w n) ≤ 2*(1+Real.log X) := SignalHarmonic.bound hE hc
  have hS : (∑ n ∈ S, w n) ≤ ∑ n ∈ E, w n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      (fun _ _ _ => div_nonneg zero_le_one (abs_nonneg _))
  have hinj : Function.Injective (fun n : ℕ => 2*n) := by
    intro a b h
    change 2*a = 2*b at h
    omega
  have hw (n : ℕ) : 1 / |((y:ℝ)+1/2)-n| = 2*w (2*n) := by
    have he : ((y:ℝ)+1/2)-n = ((c:ℝ)-(↑(2*n:ℕ):ℝ))/2 := by
      dsimp [c]
      push_cast
      ring
    simp only [w, he, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      div_div_eq_mul_div, one_mul, mul_one_div]
  change (∑ n ∈ I, 1 / |((y:ℝ)+1/2)-n|) ≤ 4*(1+Real.log X)
  calc
    _ = ∑ n ∈ I, 2*w (2*n) := Finset.sum_congr rfl fun n _ => hw n
    _ = 2*∑ n ∈ S, w n := by
      change _ = 2*∑ n ∈ I.image (fun n : ℕ => 2*n), w n
      rw [← Finset.mul_sum, Finset.sum_image hinj.injOn]
    _ ≤ 2*∑ n ∈ E, w n := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 2*(2*(1+Real.log X)) := mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = _ := by ring

end BPSW.PerronHalf

#check @BPSW.PerronHalf.bound
#print axioms BPSW.PerronHalf.bound