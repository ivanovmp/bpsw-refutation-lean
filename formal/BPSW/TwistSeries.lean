import BPSW.SieveTwist

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistSeries


open scoped LSeries.notation ArithmeticFunction
open LSeries DirichletCharacter BPSW.SieveTwist BPSW.SieveZero

noncomputable def spin (t : ℝ) (n : ℕ) :=
  Complex.exp (-(↑(Real.log n):ℂ) * (t*Complex.I))

noncomputable def value (f : ℂ → ℂ) (a t : ℝ) :=
  a * (logDeriv f (center a+t*Complex.I)).re

theorem norm_spin (t : ℝ) (n : ℕ) : ‖spin t n‖ = 1 := by
  simp only [spin,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,neg_zero,
    zero_mul,sub_zero,Real.exp_zero]

theorem twice (t : ℝ) (n : ℕ) : spin (2*t) n = spin t n ^ 2 := by
  unfold spin
  rw [sq,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem term_shift (f : ℕ → ℂ) (a t : ℝ) (n : ℕ) :
    term f (center a+t*Complex.I) n = term f (center a) n * spin t n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term_of_ne_zero hn,term_of_ne_zero hn,Complex.cpow_def_of_ne_zero hn',
    Complex.cpow_def_of_ne_zero hn',← Complex.natCast_log,spin, mul_add,
    Complex.exp_add,neg_mul,Complex.exp_neg]
  ring

theorem series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum (fun n : ℕ => mass a n * (χ (n : ZMod q) * spin t n).re)
      (-value (LFunction χ) a t) := by
  have hs : 1 < (center a+t*Complex.I).re := by simp [center,ha]
  have h := (LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  change HasSum _ (LSeries (↗χ * ↗Λ) (center a+t*Complex.I)) at h
  rw [LSeries_twist_vonMangoldt_eq χ hs, ← deriv_LFunction_eq_deriv_LSeries χ hs,
    ← LFunction_eq_LSeries χ hs,neg_div,← logDeriv_apply] at h
  have hh := (Complex.hasSum_re h).mul_left a
  rw [Complex.neg_re,mul_neg] at hh
  refine hh.congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,mass]
  have he := BPSW.SieveTaylor.log_term (↗χ * ↗Λ) (1+a) 0 (Nat.pos_of_ne_zero hn)
  rw [Function.iterate_zero_apply, Complex.ofReal_add, Complex.ofReal_one] at he
  rw [term_shift]
  unfold center mass
  rw [he,Pi.mul_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end BPSW.TwistSeries

#check @BPSW.TwistSeries.norm_spin
#check @BPSW.TwistSeries.twice
#check @BPSW.TwistSeries.term_shift
#check @BPSW.TwistSeries.series
#print axioms BPSW.TwistSeries.norm_spin
#print axioms BPSW.TwistSeries.twice
#print axioms BPSW.TwistSeries.term_shift
#print axioms BPSW.TwistSeries.series
