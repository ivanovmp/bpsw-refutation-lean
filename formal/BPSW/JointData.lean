import BPSW.JointTail
import BPSW.JointItem
import BPSW.JointPaid
import BPSW.JointAmp
import BPSW.NumberUnits

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointData

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointTail BPSW.JointItem

structure Ready (o : Base s d r) (R M : ℕ) (x : Numbers s d r m) : Prop where
  smalls : Basic o m
  more : Further o m
  shape : Shape (F o) R M (freq o m) (k o m/50) (2^Pbit o m) x
  paid : 4*(3+(bits s m+1)*CutoffPaid.count x) ≤ v o m
  amp : x.a*(2*x.G+1) ≤ (W s m:ℝ)^804
  eta : x.a*(2*x.G+1)/(Z s d m:ℝ) ≤ 1/(2:ℝ)^(bits s m/(2*d))

theorem eventual (R M : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ x : Numbers s d r m,
    Shape (F o) R M (freq o m) (k o m/50) (2^Pbit o m) x → Ready o R M x := by
  filter_upwards [basic o,further o,JointPaid.eventual o R,JointAmp.eventual o R]
    with m hb hf hp ha
  intro x hx
  exact ⟨hb,hf,hx,hp x hx,(ha x hx).1,(ha x hx).2⟩

variable {R M : ℕ} {x : Numbers s d r m}
variable (u : Ready o R M x)
include u

theorem bounds :
    X s m+1 ≤ 2^(bits s m+1) ∧ W s m^1000 ≤ 2^Pbit o m ∧
    (2^Pbit o m)^7000 ≤ W s m^r ∧
    (W s m)^1600 ≤ Z s d m ∧ bits s m + 1 ≤ k o m := by
  have he := (JointHeight.bounds o u.smalls.hm).2.2.2.2.2
  have hw : W s m ≤ k o m := (Nat.le_self_pow (by decide : 800 ≠ 0) _).trans u.smalls.hk
  refine ⟨?_,?_,?_,?_,u.smalls.hn.trans hw⟩
  · rw [X,pow_succ]
    have := Nat.one_le_pow (bits s m) 2 (by decide); omega
  · rw [W,← pow_mul,Pbit]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.mul_le_mul_right (step s m) o.hP])
  · rw [W,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [he])
  · rw [W,← pow_mul,(JointAmp.place o m).2]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [(JointAmp.place o m).1, Nat.zero_le (step s m)])

theorem ceiling : CleanNeeds.ceiling x ≤ 2^v o m := by
  refine (NumberUnits.ceiling x (bounds o u).1).trans ?_
  exact Nat.pow_le_pow_right (by decide) (by have := u.paid; omega)

end BPSW.JointData

#check @BPSW.JointData.eventual
#check @BPSW.JointData.ceiling
#check @BPSW.JointData.bounds
#print axioms BPSW.JointData.eventual
#print axioms BPSW.JointData.ceiling
#print axioms BPSW.JointData.bounds
