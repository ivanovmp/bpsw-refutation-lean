import BPSW.BalanceStrip
import BPSW.BalanceWave

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalanceMass


open scoped ArithmeticFunction
open Filter DirichletCharacter BPSW.SieveZero BPSW.BalanceWave BPSW.BalanceStrip

variable {b D : ℕ} {g : ℕ → ℝ} {A : ℂ → ℂ}

def Radius (b : ℕ) : Prop :=
  let z := center (1/(b:ℝ))
  ‖riemannZeta z‖ ≤ 2*(b:ℝ) ∧ -(logDeriv riemannZeta z).re ≤ 2*(b:ℝ)

theorem eventual : ∀ᶠ b : ℕ in atTop, Radius b := by
  obtain ⟨ε,hε,h⟩ := SievePole.radius
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop N] with b hb
  have hc := hN.trans_le (Nat.cast_le.mpr hb)
  have hb' : (0:ℝ) < b := (by positivity : 0 < 1/ε).trans hc
  have ht : 1/(b:ℝ) < ε := by
    rw [div_lt_iff₀ hb',mul_comm]
    exact (div_lt_iff₀ hε).mp hc
  obtain ⟨h₁,h₂⟩ := h _ (by positivity) ht
  unfold score at h₂
  rw [one_div,inv_mul_le_iff₀ hb'] at h₁
  rw [one_div,le_inv_mul_iff₀ hb'] at h₂
  unfold Radius
  simp only [one_div]
  constructor <;> linarith

theorem at_center (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hA : Poly D b (1 : DirichletCharacter ℂ 1) A) :
    ‖A (center (1/(b:ℝ)))‖ ≤ 2 := by
  let z := center (1/(b:ℝ))
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hz : z-1 = (↑(1/(b:ℝ)):ℂ) := by simp [z,center]
  have ha : |z.re-1| ≤ 2*TwistPrice.width D b := by
    simp only [z,center,Complex.add_re,Complex.one_re,Complex.ofReal_re,add_sub_cancel_left,
      abs_of_pos (by positivity : 0 < 1/(b:ℝ))]
    linarith [show 0 < 1/(b:ℝ) by positivity]
  have ht := hA.slope z ha
  have hne : z ≠ 1 := fun h => by
    rw [h,sub_self] at hz
    exact (Complex.ofReal_ne_zero.mpr (by positivity : 1/(b:ℝ) ≠ 0)) hz.symm
  rw [dslope_of_ne _ hne,slope_def_field,hA.one rfl,norm_div,hz,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),
    mul_one_div_cancel hp.ne'] at ht
  have hl := norm_add_le (A z - 1) 1
  rw [sub_add_cancel,norm_one] at hl
  change ‖A z‖ ≤ 2
  linarith

noncomputable def adm (b : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Λ n + g n) * Real.exp (-(1+1/(b:ℝ))*Real.log n)

def Expands {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (g : ℕ → ℝ) (A : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 1 < z.re → HasSum (fun n => (g n:ℂ)*wave χ z n) (A z * LFunction χ z)

theorem major (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hr : Radius b) (hA : Poly D b (1 : DirichletCharacter ℂ 1) A)
    (he : Expands (1 : DirichletCharacter ℂ 1) g A) :
    ∃ R : ℝ, HasSum (adm b g) R ∧ R ≤ 6*(b:ℝ) := by
  let z := center (1/(b:ℝ))
  have hz : 1 < z.re := by simp [z,center]; omega
  have h := (mangoldt (1 : DirichletCharacter ℂ 1) hz).add (he z hz)
  rw [LFunction_modOne_eq] at h
  refine ⟨_,(Complex.hasSum_re h).congr_fun ?_,?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn,adm,wave]
    have hχ : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [Subsingleton.eq_one (n : ZMod 1),map_one]
    have hz' : z = (↑(1+1/(b:ℝ)):ℂ) := by simp [z,center]
    simp only [adm,wave,if_neg hn,hχ,one_mul,hz',← Complex.ofReal_neg,← Complex.ofReal_mul,
      ← Complex.ofReal_exp,← Complex.ofReal_add,Complex.ofReal_re,add_mul]
  · rw [Complex.add_re,Complex.neg_re]
    have ht := (Complex.re_le_norm (A z * riemannZeta z))
    rw [norm_mul] at ht
    have hh := ht.trans (mul_le_mul (at_center hb hw hA) hr.1 (norm_nonneg _) (by norm_num))
    exact (add_le_add hr.2 hh).trans_eq (by ring)

end BPSW.BalanceMass

#check @BPSW.BalanceMass.eventual
#check @BPSW.BalanceMass.at_center
#check @BPSW.BalanceMass.major
#print axioms BPSW.BalanceMass.eventual
#print axioms BPSW.BalanceMass.at_center
#print axioms BPSW.BalanceMass.major
