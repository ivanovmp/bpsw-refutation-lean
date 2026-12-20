import BPSW.RareFiber
import BPSW.SignalMean
import BPSW.SignalDegree

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RareMean


open BPSW.RarePower BPSW.SignalPhase BPSW.ArcGrid
variable {A : Finset ℕ} {Y X J R b y P m : ℕ} {w : ℕ → ℂ}

theorem bound (ha : A.card ≤ Y) (hw : ∀ a ∈ A, ‖w a‖ = 1/(Y:ℝ))
    (h : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hc : ∀ n : ℕ, (fiber A J n).card ≤ R)
    (hb : 32 ≤ b) (hX : X = 2^b) (hY : Y = 2^y)
    (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) :
    (∑ k ∈ freq m, ‖(∑ a ∈ A, w a * rot P Y k a)^J‖^2) ≤
      4*(P:ℝ)*(b:ℝ)^288*R*2^(J+b%(y+1)) := by
  obtain ⟨hx,he,hpx,hr⟩ := SignalDegree.bound hb hX hY hJ hP hm
  have hp : 0 < P := by omega
  have hy : 0 < Y := by rw [hY]; positivity
  simp only [RarePower.expand h hy hx w P]
  have hs := SignalMean.bound (H := Y^J) (E := Finset.Icc 1 X)
    (n := fun n => n) (by positivity) hp hpx (fun _ hn => hn)
    (fun _ _ _ _ h => h) m (coef A J w)
  refine hs.trans ((mul_le_mul hr (RareFiber.bound ha hy hw h hx hc)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [hm,he]
  push_cast
  field_simp

end BPSW.RareMean

#check @BPSW.RareMean.bound
#print axioms BPSW.RareMean.bound
