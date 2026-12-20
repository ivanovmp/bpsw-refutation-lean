import BPSW.SievePage

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical LSeries.notation ArithmeticFunction
open LSeries DirichletCharacter BPSW.SievePeak BPSW.SieveZero

namespace BPSW.SieveDerivative

variable {q : ℕ} [NeZero q] {d : ℝ}

noncomputable def atom (χ : DirichletCharacter ℂ q) (g : ℕ → ℝ) (n : ℕ) :=
  (g n : ℂ) * (↑((n:ℝ)⁻¹) * (Λ n : ℂ) * χ (n : ZMod q))

theorem summable (χ : DirichletCharacter ℂ q) (hd : 0 < d) (m : ℕ) :
    ∃ z : ℂ, HasSum (atom χ (kernel d m)) z ∧
      ‖z‖ = ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ := by
  let f := ↗χ * ↗Λ
  have hs : 1 < (center d).re := by simp [center,hd]
  have ha : abscissaOfAbsConv f ≤ ((1:ℝ) : EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      LSeriesSummable_twist_vonMangoldt χ (by simpa using hy)
  have he := ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  have h : (fun s => -logDeriv (LFunction χ) s) =ᶠ[nhds (center d)] LSeries f := by
    have hu : {s : ℂ | 1 < s.re} ∈ nhds (center d) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hu] with s h'
    unfold f
    rw [LSeries_twist_vonMangoldt_eq χ h',logDeriv_apply,
      deriv_LFunction_eq_deriv_LSeries χ h',LFunction_eq_LSeries χ h',neg_div]
  refine ⟨LSeries (logMul^[m] f) (center d),?_,?_⟩
  · have hh : LSeriesSummable (logMul^[m] f) (center d) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [absicssaOfAbsConv_logPowMul])
    refine hh.hasSum.congr_fun ?_
    intro n
    by_cases hn : n = 0
    · simp [hn,atom]
    have ht := SieveTaylor.log_term f (1+d) m (Nat.pos_of_ne_zero hn)
    rw [Complex.ofReal_add, Complex.ofReal_one] at ht
    unfold center atom
    rw [ht]
    unfold f kernel
    rw [add_mul, one_mul,Real.exp_add,Real.exp_log (by positivity)]
    simp only [Pi.mul_apply,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_inv]
    ring
  · have hh := congrArg (fun z : ℂ => ‖z‖) (h.iteratedDeriv_eq m)
    rw [iteratedDeriv_fun_neg,LSeries_iteratedDeriv m he] at hh
    simpa using hh.symm

theorem scaled (χ : DirichletCharacter ℂ q) (hd : 0 < d) (m : ℕ)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ z : ℂ, HasSum (atom χ (fun n => A * kernel d m n)) z ∧
      ‖z‖ = A * ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ := by
  obtain ⟨z,hz,he⟩ := summable χ hd m
  refine ⟨(A:ℂ)*z,(hz.mul_left (A:ℂ)).congr_fun ?_,?_⟩
  · intro n
    simp only [atom,Complex.ofReal_mul,mul_assoc]
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hA,he]

end BPSW.SieveDerivative

#check @BPSW.SieveDerivative.summable
#check @BPSW.SieveDerivative.scaled
#print axioms BPSW.SieveDerivative.summable
#print axioms BPSW.SieveDerivative.scaled
