import BPSW.SieveConfigured

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open Filter BPSW.SieveDyadic BPSW.SieveMean BPSW.SieveRadix

namespace BPSW.SieveBridgeCount

theorem count : ∀ᶠ v : ℕ in atTop,
    lo v ≤ (tags (lo v) (hi v)).card * v^30 := by
  obtain ⟨T,hT⟩ := SieveMass.mass
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 20000,dominates 1 1] with v ht hv h
  obtain ⟨_,_,_,_,hl,hh⟩ := SieveRadix.shape hv
  have he : v ≤ cut v := by
    rw [one_mul,pow_one] at h
    unfold cut
    exact_mod_cast h
  have hvi : 1 ≤ v := by omega
  have h0 : T ≤ mid v := ht.trans (he.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_self_pow₀ hvi (by decide : (8:ℕ) ≠ 0))).trans hl))
  have hs := SieveShift.shifts (by omega : 1000 ≤ v)
  have hu := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ha : 0 < axis v := by unfold axis; positivity
  have hm := hT h0 hl hh ha (centre v) hs.2.2.2.2
  have hx : 0 < lo v := by unfold lo; positivity
  have hy : 0 < SievePoint.height (hi v) := by
    have hh' : 1 ≤ hi v := by unfold hi; exact Nat.one_le_pow _ _ (by decide)
    exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by exact_mod_cast hh'))
  have hs' : 1/16 ≤ ∑ _p ∈ tags (lo v) (hi v), (v:ℝ)^10 / lo v := by
    refine hm.trans (Finset.sum_le_sum fun p hp => ?_)
    have hl' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (SievePoint.weight (fun n _ => SieveProfile.good ha (deg v+1) n) hp).2.trans
      ((div_le_div_of_nonneg_left hy.le (by positivity) (Nat.cast_le.mpr hl'.le)).trans
        (div_le_div_of_nonneg_right (SievePolynomial.height hv).2 (by positivity)))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by norm_num)
    (by positivity),one_mul,mul_assoc] at hs'
  have hv16 : (16:ℝ) ≤ v := by exact_mod_cast (show 16 ≤ v by omega)
  have he' : (v:ℝ)^10 * 16 ≤ (v:ℝ)^30 := by
    refine (mul_le_mul_of_nonneg_left hv16 (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  exact_mod_cast hs'.trans (mul_le_mul_of_nonneg_left he' (by positivity))

theorem quotas {X Y n z M b P : ℕ} (hx : 0 < X) (hxy : X ≤ Y) (hz : 1 < z)
    (hp : P^2 ≤ b) (hu : z^441 ≤ b) (hn : 2*n*M ≤ X) (hr : 8*Y*M ≤ z*X) :
    ((n:ℝ) + 2*((Y:ℝ)+1)/z)*M ≤ X ∧ M*P ≤ b := by
  have hy : 1 ≤ Y := hx.trans_le hxy
  have h1 : 2*(n:ℝ)*M ≤ X := by exact_mod_cast hn
  have h2 : 8*(Y:ℝ)*M ≤ (z:ℝ)*X := by exact_mod_cast hr
  constructor
  · have hh : (1:ℝ) ≤ Y := by exact_mod_cast hy
    rw [add_mul]
    have he : 2*((Y:ℝ)+1)/z*M ≤ (X:ℝ)/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) M)]
    linarith
  · have hm : M ≤ z := by
      apply Nat.le_of_mul_le_mul_right _ hx
      exact (show M*X ≤ 8*Y*M by nlinarith [Nat.mul_le_mul_right M hxy]).trans hr
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,sq b]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hm _).trans
      ((Nat.pow_le_pow_right hz.le (by decide : 2 ≤ 441)).trans hu)) hp

end BPSW.SieveBridgeCount

#check @BPSW.SieveBridgeCount.count
#check @BPSW.SieveBridgeCount.quotas
#print axioms BPSW.SieveBridgeCount.count
#print axioms BPSW.SieveBridgeCount.quotas
