import BPSW.WideDiff
import BPSW.SieveDyadic
import Mathlib.NumberTheory.Harmonic.Bounds

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideShort


open BPSW.WideDiff BPSW.BalanceWave
variable {b m a : ℕ} {R : ℝ} {z : ℂ}

private theorem piece {q n : ℕ} (χ : DirichletCharacter ℂ q) (hz : |z.re-1| ≤ 4*R)
    (hn : 0 < n) (hu : n ≤ 2^a)
    (hl : Real.exp (4*R*((a:ℝ)*Real.log 2)) ≤ Real.sqrt b) :
    ‖wave χ z n‖ ≤ Real.sqrt b * (n:ℝ)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : Real.log n ≤ (a:ℝ)*Real.log 2 := by
    have h := Real.log_le_log hn' (Nat.cast_le.mpr hu)
    rwa [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have ht := mul_le_mul (show 1-z.re ≤ 4*R by linarith [(abs_le.mp hz).1]) he
    (Real.log_nonneg (by exact_mod_cast hn)) ((abs_nonneg _).trans hz)
  rw [wave,if_neg hn.ne',norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.neg_re,← div_eq_mul_inv,le_div_iff₀ hn']
  calc
    _ = Real.exp ((1-z.re)*Real.log n) := by
      rw [show (1-z.re)*Real.log n = -z.re*Real.log n + Real.log n by ring,
        Real.exp_add,Real.exp_log hn']
    _ ≤ _ := (Real.exp_le_exp.mpr ht).trans hl

theorem initial {q : ℕ} (χ : DirichletCharacter ℂ q) (hb : 64 ≤ b) (ha : a ≤ b)
    (hz : |z.re-1| ≤ 4*R) (hl : Real.exp (4*R*((a:ℝ)*Real.log 2)) ≤ Real.sqrt b) :
    ‖S χ (2^a) z‖ ≤ 2*(b:ℝ)*Real.sqrt b := by
  have hh := harmonic_le_one_add_log (2^a)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow] at hh
  have he : Finset.Ioc 0 (2^a:ℕ) = Finset.Icc 1 (2^a) := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hc : (a:ℝ)*Real.log 2 ≤ b :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2).trans (Nat.cast_le.mpr ha)
  rw [S,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn =>
    piece χ hz (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 hl).trans ?_)
  rw [← Finset.mul_sum,mul_comm (2*(b:ℝ))]
  exact mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (Real.sqrt_nonneg _)

theorem pole (hb : 64 ≤ b) (ha : a ≤ m) (hz : |z.re-1| ≤ 4*R)
    (hr : 0 < R) (hr' : 4*R ≤ 1/4) (hi : R⁻¹ ≤ (b:ℝ)) (hn : R ≤ ‖z-1‖)
    (hl : Real.exp (4*R*((a:ℝ)*Real.log 2)) ≤ Real.sqrt b)
    (ht : a < m → (2:ℝ)^m ≤ |z.im|^3) :
    Real.exp ((1-z.re)*Real.log 2)^m ≤ ‖z-1‖*((b:ℝ)*Real.sqrt b) := by
  have hh : 1-z.re ≤ 4*R := by linarith [(abs_le.mp hz).1]
  rw [← Real.exp_nat_mul,mul_left_comm]
  rcases ha.eq_or_lt with he|he
  · subst m
    refine ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (a:ℝ)*Real.log 2))).trans hl).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) ((inv_le_iff_one_le_mul₀ hr).mp hi |>.trans
      ((mul_comm (b:ℝ) R).le.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))))
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have he' : Real.exp ((1-z.re)*((m:ℝ)*Real.log 2)) ≤ |z.im| := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (abs_nonneg _)
    refine le_trans ?_ (ht he)
    rw [← Real.exp_nat_mul,← Real.exp_log (by positivity : 0 < (2:ℝ)^m),Real.log_pow,
      Real.exp_le_exp,← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    norm_num
    linarith
  have hi' := Complex.abs_im_le_norm (z-1)
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hi'
  exact (he'.trans hi').trans (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le hb' (Real.one_le_sqrt.mpr hb')))

end BPSW.WideShort

#check @BPSW.WideShort.initial
#check @BPSW.WideShort.pole
#print axioms BPSW.WideShort.initial
#print axioms BPSW.WideShort.pole
