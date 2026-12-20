import BPSW.ArcMajorError

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcBudget


open BPSW.ArcMajorError

theorem numeric {b Y L μ a : ℝ} (hb : 32 ≤ b) (hY : 40960*b^214 ≤ Y)
    (hL : 0 ≤ L) (hm : 0 ≤ μ) (hc : L*μ ≤ 16 / b^287) (ha : a ≤ 8192*b^64) :
    (2 + L*Y*μ * a) * (128*L*Y*b^12) ≤ L*Y^2 / (80*b^202) := by
  have hb' : 0 < b := by linarith
  have hy : 0 ≤ Y := le_trans (by positivity) hY
  have hp : 2684354560 ≤ b^9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hb 9)
  have he : 2 * (128*L*Y*b^12) ≤ L*Y^2 / (160*b^202) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hY
      (by positivity : 0 ≤ L*Y)).trans_eq (by ring))
    ring
  have hf : L*Y*μ*a * (128*L*Y*b^12) ≤ L*Y^2 / (160*b^202) := by
    rw [show L*Y*μ*a = L*μ*Y*a by ring]
    have hu := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ L*μ*Y)
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hy)
      (by positivity : 0 ≤ 8192*b^64)
    refine (mul_le_mul_of_nonneg_right (hu.trans hv) (by positivity : 0 ≤ 128*L*Y*b^12)).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ L*Y^2/(160*b^211))).trans_eq ?_)
    · field_simp
      ring
    · field_simp
  rw [add_mul]
  exact (add_le_add he hf).trans_eq (by ring)

theorem bound {b Y L : ℕ} {μ lam : ℝ} (hb : 32 ≤ b) (hY : 40960*b^214 ≤ Y)
    (hm : 0 ≤ μ) (hc : (L:ℝ)*μ ≤ 16 / (b:ℝ)^287)
    (hl : 1+Real.log (↑(16*Y*L:ℕ):ℝ) ≤ 4*(b:ℝ))
    (ha : |lam| ≤ 2*(b:ℝ)^64) :
    error b Y L μ lam ≤ (L:ℝ)*Y^2 / (80*(b:ℝ)^202) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h2 := pow_le_pow_right₀ h1 (show 1 ≤ 64 by decide)
  rw [pow_one] at h2
  exact numeric (b := b) (by exact_mod_cast hb) (by exact_mod_cast hY)
    (Nat.cast_nonneg L) hm hc (by linarith)

end BPSW.ArcBudget

#check @BPSW.ArcBudget.numeric
#check @BPSW.ArcBudget.bound
#print axioms BPSW.ArcBudget.numeric
#print axioms BPSW.ArcBudget.bound
