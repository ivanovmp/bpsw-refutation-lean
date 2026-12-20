import BPSW.MassGap

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox
open BPSW.BoxDyadic (D)

namespace BPSW.MassCost


variable {K w m n s t z u L : ℕ} {M μ : ℝ}

theorem costs (hn : 0 < n) (hu : 2^u ≤ z) (ht : t ≤ z)
    (hd : D s m * z^L * 2^u ≤ n)
    (ha : 128*23041*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u)
    (hb : 512*M*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u * μ) (hc : μ ≤ center s m) (hM : 0 ≤ M) (hμ : 0 < μ) :
    scale n * (23040 * D s m * (z:ℝ)^L + (t:ℝ)^L) ≤ 1/128 ∧
    MassCriterion.Price s m n z M := by
  let h := Real.log (↑(2*n:ℕ):ℝ)
  let Y := (D s m:ℝ) * (z:ℝ)^L
  have hh : 0 ≤ h := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have hz : (2:ℝ)^u ≤ z := by exact_mod_cast hu
  have hz' : 0 < (z:ℝ) := lt_of_lt_of_le (by positivity) hz
  have hD : 1 ≤ D s m := by unfold D; exact Nat.pow_pos (by decide)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hd' : Y*(2:ℝ)^u ≤ n := by unfold Y; exact_mod_cast hd
  have hu' : (t:ℝ)^L ≤ Y := by
    unfold Y
    exact_mod_cast (Nat.pow_le_pow_left ht L).trans (Nat.le_mul_of_pos_left _ hD)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change 128*23041*h ≤ _ at ha
  change 512*M*h ≤ _ at hb
  constructor
  · rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change h * _ ≤ _
    have hr : h * (t:ℝ)^L ≤ h*Y := mul_le_mul_of_nonneg_left hu' hh
    have hc' := mul_le_mul_of_nonneg_right ha hy
    unfold Y at *
    linarith only [hr,hc',hd']
  · have h1 := hb.trans (mul_le_mul hz hc hμ.le (by positivity))
    rw [MassCriterion.Price,scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change h * _ ≤ _
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hz']
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (mul_nonneg hh hM)]

theorem eventual (K w : ℕ) (hM : 0 ≤ M) (hμ : 0 < μ) :
    ∀ᶠ u : ℕ in atTop, ∀ {m n : ℕ}, m ≤ 2*w*u → 2*n = 2^(K*m) →
      128*23041*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u ∧
      512*M*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u * μ := by
  filter_upwards [SieveDyadic.dominates (128*23041*K*2*w) 1,
    SieveDyadic.dominates (512*M*K*2*w/μ) 1] with u ha hb
  intro m n hm hn
  have hh : Real.log (↑(2*n:ℕ):ℝ) ≤ (K:ℝ)*(2*w*u) := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
    exact (mul_le_of_le_one_right (by positivity) SieveDyadic.log_bounds.2).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))
  rw [pow_one] at ha hb
  rw [div_mul_eq_mul_div,div_le_iff₀ hμ] at hb
  constructor
  · linarith only [hh,ha]
  · linarith only [mul_le_mul_of_nonneg_left hh hM,hb]

end BPSW.MassCost

#check @BPSW.MassCost.costs
#check @BPSW.MassCost.eventual
#print axioms BPSW.MassCost.costs
#print axioms BPSW.MassCost.eventual
