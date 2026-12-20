import BPSW.DiffMean
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.GramLog

theorem slope (i : ℕ) {x : ℝ} (hx : 0 < x) (P u : ℕ) (hp : 0 < P) :
    HasDerivAt (fun t : ℝ => (i.factorial:ℝ)*u/((P:ℝ)*t^(i+1)))
      (-(((i+1).factorial:ℝ)*u/((P:ℝ)*x^(i+2)))) x := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hne : (P:ℝ)*x^(i+1) ≠ 0 := (mul_pos hpR (pow_pos hx _)).ne'
  have hg := (hasDerivAt_pow (i+1) x).const_mul (P:ℝ)
  have hc := hasDerivAt_const x ((i.factorial:ℝ)*(u:ℝ))
  have hd := hc.fun_div hg hne
  have he :
      ((0:ℝ)*((P:ℝ)*x^(i+1)) - (i.factorial:ℝ)*u*((P:ℝ)*(↑(i+1:ℕ)*x^(i+1-1)))) /
          ((P:ℝ)*x^(i+1))^2 = -(((i+1).factorial:ℝ)*u/((P:ℝ)*x^(i+2))) := by
    simp only [zero_mul, zero_sub, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    rw [pow_succ x (i+1), pow_succ x i]
    field_simp [hx.ne', hpR.ne']
  simpa only [he] using hd

theorem first {x : ℝ} (hx : 0 < x) {P V : ℕ} (hp : 0 < P) (hv : 0 < V) (u : ℕ) :
    HasDerivAt (fun t : ℝ => Real.log (t/V)/P*u)
      (((0:ℕ).factorial:ℝ)*u/((P:ℝ)*x^(0+1))) x := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hvR : (0:ℝ) < V := by exact_mod_cast hv
  have hg := (hasDerivAt_id' x).div_const (V:ℝ)
  have hh := (((hg.log (div_pos hx hvR).ne').div_const (P:ℝ)).mul_const (u:ℝ))
  have he : (1/(V:ℝ))/(x/(V:ℝ))/(P:ℝ)*(u:ℝ) =
      (((0:ℕ).factorial:ℝ)*u/((P:ℝ)*x^(0+1))) := by
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_mul]
    rw [div_div_div_cancel_right₀ hvR.ne']
    field_simp [hpR.ne', hx.ne']
  simpa only [he] using hh

theorem envelope {V P : ℕ} (hv : 0 < V) (hp : 0 < P) (u j : ℕ) :
    DiffMean.Envelope (V:ℝ) ((↑(2*V:ℕ):ℝ)+1)
      ((j.factorial:ℝ)*u/((P:ℝ)*(3*(V:ℝ))^(j+1)))
      ((j.factorial:ℝ)*u/((P:ℝ)*(V:ℝ)^(j+1)))
      (fun t : ℝ => (j.factorial:ℝ)*u/((P:ℝ)*t^(j+1))) := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hvR : (0:ℝ) < V := by exact_mod_cast hv
  have hv₁ : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V from hv)
  constructor
  · intro x hx
    have hx₀ : 0 < x := hvR.trans_le hx.1
    have hxmax : x ≤ 3*(V:ℝ) := by
      have hh := hx.2
      push_cast at hh
      linarith only [hh, hv₁]
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (pow_pos hx₀ _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hxmax _) hpR.le)
    · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (pow_pos hvR _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvR.le hx.1 _) hpR.le)
  · intro x hx y _ hxy
    have hx₀ : 0 < x := hvR.trans_le hx.1
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (pow_pos hx₀ _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hxy _) hpR.le)

end BPSW.GramLog

#check @BPSW.GramLog.slope
#check @BPSW.GramLog.first
#check @BPSW.GramLog.envelope
#print axioms BPSW.GramLog.slope
#print axioms BPSW.GramLog.first
#print axioms BPSW.GramLog.envelope