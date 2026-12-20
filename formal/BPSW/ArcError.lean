import BPSW.ArcFee
import BPSW.ArcMoment
import BPSW.ArcForm

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcError


open BPSW.ArcBox BPSW.ArcNode BPSW.ArcSmooth BPSW.ArcClip

noncomputable def mu (P : ℝ) (M : ℕ) := 5*P/(M:ℝ) * (2*(1+Real.log M))
variable {Y L M m : ℕ} [NeZero M] {P : ℝ}

theorem position (hY : 0 < Y) (hL : 0 < L) (x y : Triple) (hx : 0 < num x) (hy : 0 < num y) :
    (((num x:ℤ) - num y:ℤ):ℝ) / Y =
      arg L (logPt Y L x) (logPt Y L y) := by
  unfold arg logPt
  rw [Real.exp_log (by positivity),Real.exp_log (by positivity)]
  push_cast
  field_simp

theorem single (hY : 0 < Y) (hL : 0 < L) (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P)
    (x y : Triple) (hx : 0 < num x) (hy : 0 < num y)
    (hu : 0 ≤ logPt Y L x ∧ logPt Y L x ≤ 3) (hv : 0 ≤ logPt Y L y ∧ logPt Y L y ≤ 3)
    (lam : ℝ) :
    ‖K lam (arg L (logPt Y L x) (logPt Y L y)) -
      ArcTransport.avg (Finset.univ : Finset (ZMod M)) (prob m P (logPt Y L x))
        (prob m P (logPt Y L y)) (fun i j => clip L lam (pt P i) (pt P j))‖ ≤
      ArcFee.fee Y L (mu P M) lam ((num x:ℤ)-num y) := by
  have hP : 0 < P := by linarith
  have hM' : 2*m < M := by omega
  have hh (z : ℝ) (j : ZMod M) : 0 ≤ prob m P z j :=
    div_nonneg (ArcFejer.nonneg _ _) (Nat.cast_nonneg _)
  have he := position hY hL x y hx hy
  rw [← he]
  exact ArcTransport.pair (fun j _ => hh _ j) (fun j _ => hh _ j)
    (mass hm hM' hP _) (mass hm hM' hP _)
    (ArcMoment.bound hm hM hp hu.1 hu.2) (ArcMoment.bound hm hM hp hv.1 hv.2)
    (mul_nonneg (rate_nonneg _ _) (by positivity)) _ _
    (fun _ _ _ _ => point hu hv (by exact_mod_cast hL : (1:ℝ) ≤ L) lam he)

end BPSW.ArcError

#check @BPSW.ArcError.position
#check @BPSW.ArcError.single
#print axioms BPSW.ArcError.position
#print axioms BPSW.ArcError.single
