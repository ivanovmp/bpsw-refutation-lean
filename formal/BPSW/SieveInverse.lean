import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical LSeries.notation ArithmeticFunction.Moebius
open LSeries DirichletCharacter

namespace BPSW.SieveInverse

variable {q : ℕ} [NeZero q] {a : ℝ}

theorem absolute (ha : 1 < a) :
    HasSum (fun n => ‖term 1 (a : ℂ) n‖) ‖riemannZeta a‖ := by
  have hs : 1 < (a:ℂ).re := by simpa using ha
  have h := (LSeriesSummable_one_iff.mpr hs).hasSum
  change HasSum _ (LSeries 1 (a : ℂ)) at h
  rw [LSeries_one_eq_riemannZeta hs] at h
  open scoped ComplexOrder in
    have he (n : ℕ) : (↑‖term 1 (a:ℂ) n‖ : ℂ) = term 1 (a:ℂ) n :=
      Complex.norm_of_nonneg' (term_nonneg (a := 1) (n := n) (by simp) a)
    apply Complex.hasSum_ofReal.mp
    simp only [he,Complex.norm_of_nonneg' (riemannZeta_pos_of_one_lt ha).le]
    exact h

theorem lower (χ : DirichletCharacter ℂ q) (ha : 1 < a) :
    1 ≤ ‖LFunction χ a‖ * ‖riemannZeta a‖ := by
  have hs : 1 < (a:ℂ).re := by simpa using ha
  have hh := LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have he := LSeries.mul_mu_eq_one χ hs
  rw [LFunction_eq_LSeries χ hs]
  calc
    (1:ℝ) = ‖LSeries ↗χ a‖ * ‖LSeries (↗χ * ↗μ) a‖ := by rw [← norm_mul,he,norm_one]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hh.hasSum.norm_le_of_bounded (absolute ha) ?_)
        (norm_nonneg _)
      intro n
      refine norm_term_le _ ?_
      rw [Pi.mul_apply,Pi.one_apply,norm_one,norm_mul]
      refine mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) ?_
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

end BPSW.SieveInverse

#check @BPSW.SieveInverse.absolute
#check @BPSW.SieveInverse.lower
#print axioms BPSW.SieveInverse.absolute
#print axioms BPSW.SieveInverse.lower
