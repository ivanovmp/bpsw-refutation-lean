import BPSW.BalanceMass
import BPSW.PerronReplace

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalanceInput


open scoped ArithmeticFunction
open BPSW.PerronReplace BPSW.PerronRight BPSW.BalanceWave BPSW.BalanceStrip BPSW.BalanceMass
open DirichletCharacter

variable {b D q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {t : ℝ} {g : ℕ → ℝ} {A : ℂ → ℂ}

omit [NeZero q] in
theorem mass (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    PerronRight.mass (coeff g χ t) (1+1/(b:ℝ)) n ≤ adm b g n := by
  by_cases hn : n = 0
  · simp [hn,PerronRight.mass,coeff,adm]
  simp only [PerronRight.mass,coeff,adm,if_neg hn,norm_mul,TwistSeries.norm_spin,
    mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
    ?_) (by positivity)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (hg n)])

theorem identity (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (he : Expands χ g A)
    (t : ℝ) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n => coeff g χ t n * Complex.exp (-z * ↑(Real.log n)))
      (series χ A (z-t*Complex.I)) := by
  have ht : 1 < (z-t*Complex.I).re := by simpa using hz
  rw [right hχ hA ht]
  refine ((mangoldt χ ht).sub (he _ ht)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,coeff,wave]
  simp only [coeff,wave,if_neg hn,TwistSeries.spin,Complex.ofReal_neg,Complex.ofReal_sub]
  rw [show -(z-t*Complex.I) * (Real.log n:ℂ) =
    -↑(Real.log n) * (-↑t*Complex.I) + -z * (Real.log n:ℂ) by ring,Complex.exp_add]
  ring

theorem input {P : ℂ → ℂ} (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hr : Radius b) (hg : ∀ n, 0 ≤ g n)
    (hp : Poly D b (1 : DirichletCharacter ℂ 1) P)
    (hpe : Expands (1 : DirichletCharacter ℂ 1) g P)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (he : Expands χ g A) (t : ℝ) :
    Input (coeff g χ t) (fun z => series χ A (z-t*Complex.I)) (1+1/(b:ℝ)) ∧
    (∑' n, PerronRight.mass (coeff g χ t) (1+1/(b:ℝ)) n) ≤ 6*(b:ℝ) := by
  obtain ⟨R,hR,hle⟩ := major hb hw hr hp hpe
  have hh := mass (χ:=χ) (t:=t) (b:=b) hg
  have hs := Summable.of_nonneg_of_le (fun n => by unfold PerronRight.mass; positivity) hh hR.summable
  refine ⟨⟨by simp [coeff],hs,?_⟩,(hs.tsum_le_tsum hh hR.summable).trans (hR.tsum_eq.le.trans hle)⟩
  intro u
  apply identity hχ hA he
  simp
  omega

end BPSW.BalanceInput

#check @BPSW.BalanceInput.mass
#check @BPSW.BalanceInput.identity
#check @BPSW.BalanceInput.input
#print axioms BPSW.BalanceInput.mass
#print axioms BPSW.BalanceInput.identity
#print axioms BPSW.BalanceInput.input
