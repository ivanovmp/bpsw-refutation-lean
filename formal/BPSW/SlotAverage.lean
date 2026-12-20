import BPSW.SlotPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotAverage


variable {n w : ℕ} {δ : ℝ}

noncomputable def paid (n w : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ rough n w, (Real.log (↑(2*n:ℕ):ℝ) / Real.log i) * f i

theorem weighted (w : ℕ) (hn : 2 ≤ n)
    (hl : Real.log (↑(2*n:ℕ):ℝ) ≤ (1+δ)*Real.log n) (hd : 0 ≤ δ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ rough n w, f i) ≤ paid n w f ∧
      paid n w f ≤ (1+δ)*(∑ i ∈ rough n w, f i) := by
  have hh (i : ℕ) (hi : i ∈ rough n w) :
      1 ≤ Real.log (↑(2*n:ℕ):ℝ) / Real.log i ∧
      Real.log (↑(2*n:ℕ):ℝ) / Real.log i ≤ 1+δ := by
    obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
    have hp := Real.log_pos (by exact_mod_cast (show 1 < i by omega) : (1:ℝ) < i)
    exact ⟨(one_le_div hp).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hu)),
      (div_le_iff₀ hp).mpr (hl.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl'.le)) (by positivity)))⟩
  rw [paid,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => le_mul_of_one_le_left (hf i) (hh i hi).1,
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hh i hi).2 (hf i)⟩

theorem scaled (w n : ℕ) (f : ℕ → ℝ) :
    scale n * (∑ i ∈ Finset.Ioc n (2*n), single w (C w) i * f i) =
      paid n w f / (n * V w) := by
  rw [scale,paid,rough,Finset.sum_filter,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold single MassConvolution.U C
  split <;> ring

theorem subtract (s m w : ℕ) :
    centerSum s m (single w (C w)) =
      (paid (N s m) w (F s m) - center s m * paid (N s m) w (fun _ => 1)) /
        (N s m * V w) := by
  unfold centerSum
  rw [scaled]
  unfold paid
  simp only [mul_sub,Finset.sum_sub_distrib,mul_one,Finset.mul_sum]
  simp only [mul_comm (center s m)]

end BPSW.SlotAverage

#check @BPSW.SlotAverage.weighted
#check @BPSW.SlotAverage.scaled
#check @BPSW.SlotAverage.subtract
#print axioms BPSW.SlotAverage.weighted
#print axioms BPSW.SlotAverage.scaled
#print axioms BPSW.SlotAverage.subtract
