import BPSW.SieveInverse

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries DirichletCharacter

namespace BPSW.TwistInverse

theorem lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : 1 < z.re) : 1 ≤ ‖LFunction χ z‖ * ‖riemannZeta (z.re:ℂ)‖ := by
  have hh := LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz)
  have he := LSeries.mul_mu_eq_one χ hz
  rw [LFunction_eq_LSeries χ hz]
  calc
    (1:ℝ) = ‖LSeries ↗χ z‖ * ‖LSeries (↗χ * ↗μ) z‖ := by rw [← norm_mul, he, norm_one]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hh.hasSum.norm_le_of_bounded (SieveInverse.absolute hz) ?_)
        (norm_nonneg _)
      intro n
      calc
        _ ≤ ‖term 1 z n‖ := by
          refine norm_term_le _ ?_
          rw [Pi.mul_apply, Pi.one_apply, norm_one, norm_mul]
          refine mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) ?_
          rw [Complex.norm_intCast]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
        _ = _ := by simp only [norm_term_eq, Complex.ofReal_re]

end BPSW.TwistInverse

#check @BPSW.TwistInverse.lower
#print axioms BPSW.TwistInverse.lower