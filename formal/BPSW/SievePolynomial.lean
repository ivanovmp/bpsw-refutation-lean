import BPSW.SieveRadix
import BPSW.SieveBudget
import BPSW.SieveMain

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 650000
open Filter BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveMain

namespace BPSW.SievePolynomial

variable {v z K : ℕ}

noncomputable def tol (v : ℕ) := 1/(v:ℝ)^80

theorem height (hv : 20000 ≤ v) :
    (bits v:ℝ)+1 ≤ (v:ℝ)^10 ∧ 1+Real.log (hi v) ≤ (v:ℝ)^10 := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have h : (bits v:ℝ)+1 ≤ (v:ℝ)^10 := by
    unfold bits
    push_cast
    linarith [pow_le_pow_right₀ hl (by decide : 7 ≤ 8),
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (v:ℝ)^8),
      pow_le_pow_right₀ hl (by decide : 9 ≤ 10), one_le_pow₀ hl (n := 8)]
  refine ⟨h,?_⟩
  unfold hi
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left log_bounds.2 (Nat.cast_nonneg (α := ℝ) (bits v))]

theorem volume (hv : 20000 ≤ v) (hz : 1 < z) (hu : z ≤ lo v) :
    factor z ≤ (v:ℝ)^17 := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have hp := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < z)
  have he := Real.log_le_log (by positivity : (0:ℝ) < z) (Nat.cast_le.mpr hu)
  unfold lo at he
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_pow] at he
  have hi : 2*(1+48*Real.log z) ≤ 98*(v:ℝ)^8 := by
    linarith [mul_le_mul_of_nonneg_left log_bounds.2 (by positivity : 0 ≤ (v:ℝ)^8),
      one_le_pow₀ hl (n := 8)]
  unfold factor
  linarith [pow_le_pow_left₀ (by positivity) hi 2,
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (v:ℝ)^16),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 16]

theorem price (hv : 20000 ≤ v) (hz : 1 < z) (hu : z ≤ lo v) (hk : K ≤ v^9) :
    (factor z + K) / tol v ≤ (v:ℝ)^98 := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have he : (K:ℝ) ≤ (v:ℝ)^9 := by exact_mod_cast hk
  have hi : factor z + K ≤ (v:ℝ)^18 := by
    linarith [volume hv hz hu,pow_le_pow_right₀ hl (by decide : 9 ≤ 17),
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (v:ℝ)^17),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 17]
  rw [tol,one_div,div_inv_eq_mul,show 98 = 18+80 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

theorem shape (J : ℕ) : ∀ᶠ v : ℕ in atTop, ∀ {z K : ℕ}, 1 < z → z ≤ lo v → K ≤ v^9 →
    SieveBudget.Shape (radix v) (lo v) (hi v) (bits v) (cut v) J
      ((v:ℝ)^10) ((v:ℝ)^170) ((factor z + K) / tol v) := by
  filter_upwards [eventually_ge_atTop 20000,eventually_ge_atTop J.factorial,
    eventually_ge_atTop (200*J),dominates 1 5440] with v hv hj hJ h
  intro z K hz hu hk
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  obtain ⟨ht,h0,hy,_,hm,h8⟩ := SieveRadix.shape hv
  have hc : (v:ℝ)^5440 ≤ cut v := by simpa [cut] using h
  have hm' : cut v ≤ radix v := (le_self_pow₀ (by change 0 < cut v; unfold cut; positivity)
    (by decide : (4:ℕ) ≠ 0)).trans ht
  have hb : (v:ℝ)^5440 ≤ radix v := hc.trans (Nat.cast_le.mpr hm')
  have hvb : v ≤ radix v := by
    exact_mod_cast (le_self_pow₀ hl (by decide : (5440:ℕ) ≠ 0)).trans hb
  have hs := price hv hz hu hk
  have hf := factor_pos hz
  have h1 : (v:ℝ) ≤ (v:ℝ)^170 := le_self_pow₀ hl (by decide)
  refine ⟨h0,hm.trans ((by omega : mid v ≤ 8*mid v).trans h8),hy,ht,by omega,hj.trans hvb,
    hJ.trans hvb,(height hv).1,(height hv).2,?_,by unfold tol; positivity,
    hs.trans (pow_le_pow_right₀ hl (by decide)),?_,by linarith,?_⟩
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hl (by decide : 10*2 ≤ 5440)).trans hb
  · have hi : 11*((v:ℝ)^10)^6 ≤ (v:ℝ)^61 := by
      rw [← pow_mul,show 61 = 10*6+1 by rfl,pow_succ' (v:ℝ) (10*6)]
      exact mul_le_mul_of_nonneg_right (by linarith : 11 ≤ (v:ℝ)) (by positivity)
    refine (mul_le_mul hs hi (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hl (by decide)
  · rw [← pow_mul]
    exact hc

end BPSW.SievePolynomial

#check @BPSW.SievePolynomial.height
#check @BPSW.SievePolynomial.volume
#check @BPSW.SievePolynomial.price
#check @BPSW.SievePolynomial.shape
#print axioms BPSW.SievePolynomial.height
#print axioms BPSW.SievePolynomial.volume
#print axioms BPSW.SievePolynomial.price
#print axioms BPSW.SievePolynomial.shape
