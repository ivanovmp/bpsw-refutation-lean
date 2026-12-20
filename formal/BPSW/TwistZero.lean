import BPSW.TwistThree
import BPSW.TwistRange
import BPSW.TwistNear

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistZero


open DirichletCharacter BPSW.SieveZero BPSW.TwistDisk BPSW.TwistRange
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T t ε : ℝ}

def Pole (ε : ℝ) : Prop := ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
  riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100

theorem principal (hχ : χ.IsPrimitive) (he : χ = 1) :
    LFunction χ = riemannZeta := by
  have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp he)
  subst q
  exact LFunction_modOne_eq

theorem lower (p : Params a R K M) (g : Growth q χ R M T)
    (hχ : χ.IsPrimitive) (hr : Pole ε) (he : 5*R ≤ ε)
    (ht : |t| ≤ 2*T) (ha : 2*a ≤ |t|) :
    -(21/100) ≤ SieveZero.score (shift (LFunction χ) t) a := by
  by_cases h : χ ≠ 1 ∨ 4*R ≤ |t|
  · linarith only [(TwistRange.test p g ht h).lower]
  push Not at h
  rw [principal hχ h.1]
  exact TwistNear.lower p.small.pos ha (by linarith only [p.small.pos,p.gap,h.2,he]) hr

def All (U : ℕ) (R M T : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], d ≤ U → ∀ ψ : DirichletCharacter ℂ d,
    ψ.IsPrimitive → Growth d ψ R M T

theorem exclude {U : ℕ} (p : Params a R K M) (g : All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ T) (ha : a ≤ |t|) (hc : χ ≠ 1 ∨ 4*R ≤ |t|) :
    ¬Near (shift (LFunction χ) t) a := by
  have ht' : |t| ≤ 2*T := by linarith only [ht,abs_nonneg t]
  refine TwistThree.exclude χ p.small.pos t p.small.score_le
    (TwistRange.test p (g q hq χ hχ) ht' hc) ?_
  intro d hd hdiv ψ hψ
  refine lower p (g _ ((Nat.le_of_dvd (NeZero.pos q) hdiv).trans hq) ψ hψ)
    hψ hr he ?_ ?_ <;> rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] <;> linarith

end BPSW.TwistZero

#check @BPSW.TwistZero.principal
#check @BPSW.TwistZero.lower
#check @BPSW.TwistZero.exclude
#print axioms BPSW.TwistZero.principal
#print axioms BPSW.TwistZero.lower
#print axioms BPSW.TwistZero.exclude
