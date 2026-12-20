import BPSW.SieveLocal

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical LSeries.notation ArithmeticFunction
open LSeries DirichletCharacter BPSW.SievePeak BPSW.SieveZero

namespace BPSW.SieveTwist

variable {a : ℝ} {q m n : ℕ} [NeZero q] [NeZero m] [NeZero n]

noncomputable def mass (a : ℝ) (n : ℕ) := a * (kernel (1+a) 0 n * Λ n)

theorem nonneg (ha : 0 < a) (n : ℕ) : 0 ≤ mass a n := by
  unfold mass kernel
  positivity

theorem series (χ : DirichletCharacter ℂ q) (ha : 0 < a) :
    HasSum (fun n : ℕ => mass a n * (χ (n : ZMod q)).re) (-score (LFunction χ) a) := by
  have hs : 1 < (center a).re := by simp [center,ha]
  have h := (LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  change HasSum _ (LSeries (↗χ * ↗Λ) (center a)) at h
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
  unfold center mass
  rw [he,Pi.mul_apply]
  simp only [Complex.re_ofReal_mul,Complex.re_mul_ofReal]
  ring

theorem principal (ha : 0 < a) : HasSum (mass a) (-score riemannZeta a) := by
  have h := series (1 : DirichletCharacter ℂ 1) ha
  rw [LFunction_modOne_eq] at h
  refine h.congr_fun ?_
  intro n
  simp [Subsingleton.eq_one (n : ZMod 1)]

private theorem trig (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4*z.re + (z^2).re := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at ht
  rw [pow_two,Complex.mul_re]
  nlinarith only [ht,sq_nonneg (1+z.re)]

theorem three (χ : DirichletCharacter ℂ q) (ha : 0 < a) :
    3 * score riemannZeta a + 4 * score (LFunction χ) a + score (LFunction (χ^2)) a ≤ 0 := by
  have hh := (((principal ha).mul_left (3:ℝ)).add
    ((series χ ha).mul_left (4:ℝ))).add (series (χ^2) ha)
  have he (n : ℕ) :
      0 ≤ 3 * mass a n + 4 * (mass a n * (χ (n : ZMod q)).re) +
        mass a n * ((χ^2) (n : ZMod q)).re := by
    rw [MulChar.pow_apply' _ two_ne_zero]
    linarith only [mul_nonneg (nonneg ha n) (trig _ (χ.norm_le_one (n : ZMod q)))]
  linarith only [hh.nonneg he]

theorem four (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (ξ : DirichletCharacter ℂ q) (ha : 0 < a) (hχ : χ^2 = 1)
    (he : ∀ k : ℕ, ξ (k : ZMod q) = χ (k : ZMod m) * ψ (k : ZMod n)) :
    score riemannZeta a + score (LFunction χ) a + score (LFunction ψ) a +
      score (LFunction ξ) a ≤ 0 := by
  have hh := (((principal ha).add (series χ ha)).add (series ψ ha)).add (series ξ ha)
  have hu (k : ℕ) : 0 ≤ 1 + (χ (k : ZMod m)).re + (ψ (k : ZMod n)).re +
      (ξ (k : ZMod q)).re := by
    rw [he k]
    have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (ψ.norm_le_one (k : ZMod n)))).1
    rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hχ) (k : ZMod m) with h|h|h <;>
      simp only [h,zero_mul,one_mul,neg_mul,Complex.neg_re,Complex.one_re,Complex.zero_re] <;>
      linarith
  have hw (k : ℕ) :
      0 ≤ mass a k + mass a k * (χ (k : ZMod m)).re + mass a k * (ψ (k : ZMod n)).re +
        mass a k * (ξ (k : ZMod q)).re := by
    linarith only [mul_nonneg (nonneg ha k) (hu k)]
  linarith only [hh.nonneg hw]

end BPSW.SieveTwist

#check @BPSW.SieveTwist.nonneg
#check @BPSW.SieveTwist.series
#check @BPSW.SieveTwist.principal
#check @BPSW.SieveTwist.three
#check @BPSW.SieveTwist.four
#print axioms BPSW.SieveTwist.nonneg
#print axioms BPSW.SieveTwist.series
#print axioms BPSW.SieveTwist.principal
#print axioms BPSW.SieveTwist.three
#print axioms BPSW.SieveTwist.four
