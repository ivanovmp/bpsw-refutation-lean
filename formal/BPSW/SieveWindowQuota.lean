import BPSW.SievePolynomial
import BPSW.SieveQuota

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 650000
open BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveMain BPSW.SievePolynomial

namespace BPSW.SieveWindowQuota

variable {v z K x d P n : ℕ} {B : ℝ}

theorem bound (hv : 20000 ≤ v) (hz : 1 < z) (hu : z ≤ lo v) (hk : K ≤ v^9)
    (hx : v^30 ≤ x) (hK : K ≤ radix v) (hZ : z^441 ≤ radix v) (hd : 0 < d) (hb : 0 < B)
    (hsize : ((n:ℝ) + 2*((hi v:ℝ)+1)/z) * ((d:ℝ)^2*B) * (v:ℝ)^30 ≤ lo v)
    (hindex : (d:ℝ)^2 * B * P * (v:ℝ)^30 ≤ radix v) :
    SieveQuota.Bounds P d z K x n (hi v) B (1/(radix v:ℝ)^2) (tol v)
      (SievePoint.height (hi v) / lo v) := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have hp : (0:ℝ) < v := by linarith
  have hy : 0 < lo v := by unfold lo; positivity
  have hr : 0 < radix v := by unfold radix; positivity
  have hf := factor_pos hz
  have hm := volume hv hz hu
  have hv30 : 0 < v^30 := by positivity
  have hx' := hv30.trans_le hx
  have hpow (i : ℕ) (hi : i+1 ≤ 30) : 512*(v:ℝ)^i ≤ (v:ℝ)^30 := by
    refine le_trans ?_ (pow_le_pow_right₀ hl hi)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc : 512*factor z ≤ (v:ℝ)^30 :=
    (mul_le_mul_of_nonneg_left hm (by norm_num)).trans (hpow 17 (by decide))
  constructor
  · have hh' : 128*SievePoint.height (hi v)*factor z ≤ (v:ℝ)^30 := by
      unfold SievePoint.height
      have h := mul_le_mul (SievePolynomial.height hv).2 hm hf.le (by positivity)
      linarith [hpow 27 (by decide),pow_nonneg hp.le 27]
    have h := (mul_le_mul_of_nonneg_left hh'
      (by positivity : 0 ≤ ((n:ℝ)+2*((hi v:ℝ)+1)/z)*((d:ℝ)^2*B))).trans hsize
    unfold SieveQuota.share
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp at h ⊢
    linarith
  · unfold tol
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ hl (by decide : 30 ≤ 80)]
  · have hm' := mul_le_mul (by exact_mod_cast hk : (K:ℝ) ≤ (v:ℝ)^9) hm hf.le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hpow 26 (by decide),(by exact_mod_cast hx : (v:ℝ)^30 ≤ x),
      pow_nonneg hp.le 26]
  · have hs : ((z^441:ℕ):ℝ) + K ≤ 2*(radix v:ℝ) := by
      linarith [(by exact_mod_cast hZ : ((z^441:ℕ):ℝ) ≤ radix v),(by exact_mod_cast hK : (K:ℝ) ≤ radix v)]
    have hi := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (d:ℝ)^2*B*P)).trans hindex
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (P:ℝ)*(1/(radix v:ℝ)^2))).trans ?_
    unfold SieveQuota.share
    field_simp
    linarith

end BPSW.SieveWindowQuota

#check @BPSW.SieveWindowQuota.bound
#print axioms BPSW.SieveWindowQuota.bound
