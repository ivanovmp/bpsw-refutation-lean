import BPSW.BandFamily

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open BPSW.BandFamily BPSW.BandGrid BPSW.MarkHarmonic

namespace BPSW.BandMass

theorem bounds {K b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (h : Family K b I P) (hprod : 2 * (g K b + 8)^K ≤ b)
    (hsum : K * (g K b + 8) ≤ 2^(Nat.log 2 b / 100)) :
    1 ≤ (∏ i ∈ I, mass (P i)) ∧
      (∏ i ∈ I, mass (P i)) ≤ (b : ℝ) * Real.log 2 ∧
      (∑ i ∈ I, mass (P i)) ≤ (2 : ℝ)^(Nat.log 2 b / 100) := by
  let B : ℝ := ((g K b + 8 : ℕ) : ℝ)
  have hm (i : ℕ) (hi : i ∈ I) : mass (P i) ≤ B := by
    simpa only [B, Nat.cast_add, Nat.cast_ofNat] using (h.size i hi).2
  have hprod' : 2 * B^K ≤ (b : ℝ) := by
    simpa only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hprod
  have hsum' : (K : ℝ) * B ≤ (2 : ℝ)^(Nat.log 2 b / 100) := by
    simpa only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hsum
  refine ⟨Finset.one_le_prod (fun i hi => (h.size i hi).1), ?_, ?_⟩
  · calc
      _ ≤ ∏ _i ∈ I, B :=
        Finset.prod_le_prod (fun i hi => zero_le_one.trans (h.size i hi).1) hm
      _ = B^K := by rw [Finset.prod_const, h.card]
      _ ≤ (b : ℝ) * (1/2) := by linarith only [hprod']
      _ ≤ (b : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left MarkRatio.log_two_limits.1 (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum hm
      _ = (K : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul, h.card]
      _ ≤ _ := hsum'

end BPSW.BandMass

#check @BPSW.BandMass.bounds
#print axioms BPSW.BandMass.bounds
