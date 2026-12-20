import BPSW.RareLimit

set_option Elab.async false
set_option maxHeartbeats 850000

open Filter

namespace BPSW.TwistBudget

theorem eventual (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ b : ℕ in atTop,
      let δ := (D:ℝ)*Real.log b/b
      let a := 2000*δ
      let K := 4*Real.log b
      let R := 400*a*K
      2 ≤ Real.log b ∧ R^2*(b:ℝ) ≤ 1 := by
  let C := 3200000*D
  have hC : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by dsimp [C]; omega)
  filter_upwards [RareLimit.eventual C 4, eventually_ge_atTop ⌈Real.exp 2⌉₊]
    with b hbRare hbExp
  let l := Nat.log 2 b+1
  let δ := (D:ℝ)*Real.log b/b
  let a := 2000*δ
  let K := 4*Real.log b
  let R := 400*a*K
  change 2 ≤ Real.log b ∧ R^2*(b:ℝ) ≤ 1
  have hExp : Real.exp 2 ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbExp)
  have hb₀ : (0:ℝ) < b := (Real.exp_pos _).trans_le hExp
  have hlog : 2 ≤ Real.log b := (Real.le_log_iff_exp_le hb₀).mpr hExp
  have hlog₀ : 0 ≤ Real.log b := (by norm_num : (0:ℝ) ≤ 2).trans hlog
  have hpow : b < (2:ℕ)^l := Nat.lt_pow_succ_log_self (by decide) b
  have hlog' : Real.log b ≤ (l:ℝ) := calc
    _ ≤ Real.log (↑((2:ℕ)^l):ℝ) := Real.log_le_log hb₀ (by exact_mod_cast hpow.le)
    _ = (l:ℝ)*Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have hr : ((C:ℝ)*(l:ℝ))^4 ≤ (b:ℝ) := by exact_mod_cast hbRare
  have hpow' : ((C:ℝ)*Real.log b^2)^2 ≤ (b:ℝ) := calc
    _ = (C:ℝ)^2*Real.log b^4 := by ring
    _ ≤ (C:ℝ)^4*(l:ℝ)^4 := mul_le_mul (pow_le_pow_right₀ hC (by decide))
      (pow_le_pow_left₀ hlog₀ hlog' _) (by positivity) (by positivity)
    _ = ((C:ℝ)*(l:ℝ))^4 := (mul_pow _ _ _).symm
    _ ≤ _ := hr
  have hR : R = (C:ℝ)*Real.log b^2/(b:ℝ) := by
    dsimp [R, a, δ, K, C]
    push_cast
    ring
  refine ⟨hlog, ?_⟩
  calc
    R^2*(b:ℝ) = ((C:ℝ)*Real.log b^2)^2/(b:ℝ) := by
      rw [hR, div_pow, pow_two (b:ℝ), div_mul_eq_mul_div, mul_div_mul_right _ _ hb₀.ne']
    _ ≤ 1 := (div_le_one hb₀).mpr hpow'

end BPSW.TwistBudget

#check @BPSW.TwistBudget.eventual
#print axioms BPSW.TwistBudget.eventual