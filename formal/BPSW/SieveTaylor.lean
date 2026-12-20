import BPSW.SievePeak
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical LSeries.notation
open LSeries DirichletCharacter BPSW.SievePeak Filter

namespace BPSW.SieveTaylor

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem log_term (f : ℕ → ℂ) (b : ℝ) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    term (logMul^[j] f) (b : ℂ) n = (kernel b j n : ℂ) * f n := by
  have he : logMul^[j] f n = (Complex.log n)^j * f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', logMul, ih, pow_succ']
      ring
  rw [term_of_ne_zero hn.ne',he,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    ← Complex.natCast_log]
  unfold kernel
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm (b:ℂ)]
  ring

theorem derivative (hχ : ∀ a b : ℕ, a < b →
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ 2*q) (j : ℕ) :
    ‖iteratedDeriv j (LFunction χ) 2‖ ≤ ((j.factorial:ℝ) / 2^j) * (2*q) := by
  have he : LFunction χ =ᶠ[nhds (2:ℂ)] LSeries ↗χ := by
    have h : {z : ℂ | 1 < z.re} ∈ nhds (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h] with z hz
    exact LFunction_eq_LSeries χ hz
  have hab : abscissaOfAbsConv ↗χ < (2:ℂ).re := by
    rw [absicssaOfAbsConv_eq_one (NeZero.ne q),← EReal.coe_one,EReal.coe_lt_coe_iff]
    norm_num
  rw [he.iteratedDeriv_eq j,LSeries_iteratedDeriv j hab,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul]
  let f := term (logMul^[j] ↗χ) 2
  have hs : Summable f := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (by rw [absicssaOfAbsConv_logPowMul]; exact hab)
  have ht := hs.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hi : Finset.Ioc 0 (N-1) = Finset.Ico 1 N := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  have hw : (∑ n ∈ Finset.range N, f n) =
      ∑ n ∈ Finset.Ioc 0 (N-1), (kernel 2 j n : ℂ) * χ (n : ZMod q) := by
    have hh : (∑ n ∈ Finset.Ioc 0 (N-1), f n) = ∑ n ∈ Finset.range N, f n := by
      rw [hi,Finset.sum_Ico_eq_sub f hN]
      simp [f]
    rw [← hh]
    refine Finset.sum_congr rfl fun n hn => ?_
    simpa only [Complex.ofReal_ofNat] using log_term ↗χ 2 j (Finset.mem_Ioc.mp hn).1
  rw [hw]
  exact SieveInterval.single _ _ (by positivity) (by positivity)
    (fun n hn => bound (by norm_num) j (Finset.mem_Ioc.mp hn).1)
    (peak (by norm_num) j _ _) (fun a b _ hab _ => hχ a b hab)

theorem upper (hn : χ ≠ 1) (hχ : ∀ a b : ℕ, a < b →
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ 2*q)
    {z : ℂ} (hz : ‖z-2‖ ≤ 3/2) : ‖LFunction χ z‖ ≤ 8*q := by
  have hg : HasSum (fun j : ℕ => (3/4:ℝ)^j * (2*q)) (8*q) := by
    rw [show 8*(q:ℝ) = (1-3/4)⁻¹ * (2*(q:ℝ)) by ring]
    exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_right (2*(q:ℝ))
  refine (Complex.hasSum_taylorSeries_of_entire (differentiable_LFunction hn) 2 z
    ).norm_le_of_bounded hg ?_
  intro j
  simp only [smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ (j.factorial:ℝ)⁻¹ * ((3/2:ℝ)^j * ((j.factorial:ℝ)/2^j * (2*q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
        (derivative hχ j) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      have hh := Nat.factorial_pos j
      rw [div_pow,div_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
      field_simp

end BPSW.SieveTaylor

#check @BPSW.SieveTaylor.log_term
#check @BPSW.SieveTaylor.derivative
#check @BPSW.SieveTaylor.upper
#print axioms BPSW.SieveTaylor.log_term
#print axioms BPSW.SieveTaylor.derivative
#print axioms BPSW.SieveTaylor.upper
