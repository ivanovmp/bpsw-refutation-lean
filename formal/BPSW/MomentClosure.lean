import BPSW.MomentInduction
import BPSW.MomentRoot
import BPSW.MarkLength

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentClosure


open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentInduction BPSW.MarkLength

theorem levels {k r : ℕ} (hk : 2^20 ≤ k) (hr : r < 2^k)
    (d j : ℕ) (hj : j+d = k^2) :
    AtLevel k r (R k r j) ((d+1)*k) (k+1+j) (k^6 + 2*k^6*d) := by
  have hk' : 1 ≤ k := by omega
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [ends hk' hr]
    exact stop (by positivity) (Nat.le_add_right _ _)
  | succ d ih =>
    by_cases hn : R k r j < k^4
    · exact stop hn (Nat.le_add_right _ _)
    have h := ih (j+1) (by omega)
    rw [show (d+1+1)*k = k+(d+1)*k by ring,
      show k^6+2*k^6*(d+1) = k^6+2*k^6*d + 2*k^6 by ring]
    have hv := bounds hk' (R k r j)
    have he : R k r j = v k (R k r j) + R k r (j+1) := by
      rw [R,Nat.add_sub_of_le hv.1]
    exact prev hk (Nat.mul_pos (Nat.succ_pos d) hk') (Nat.mul_le_mul_right _ (by omega))
      (MarkBudget.threshold hk (by omega)) (le_of_not_gt hn) he hv.2.1 hv.2.2 h

theorem estimate : MomentRoot.Estimate := by
  intro k r hk hr
  have hh := levels hk hr (k^2) 0 (by omega) 1 1 one_ne_zero (fun _ => 1)
    (fun _ => zero_le_one)
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (MarkBudget.total hk) _))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem bound : MomentGoal.Bound := MomentRoot.reduce estimate

theorem wide : TwistTarget.Wide :=
  WideGoal.wide (DyadFixed.dyadic (MomentGoal.reduce bound))

theorem slot : SignedGoal.Slot := BalanceSlot.slot (TwistTarget.band wide)

theorem not_correct_ss (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  SignedGoal.not_correct_ss slot hm

end BPSW.MomentClosure

#check @BPSW.MomentClosure.levels
#check @BPSW.MomentClosure.estimate
#check @BPSW.MomentClosure.bound
#check @BPSW.MomentClosure.wide
#check @BPSW.MomentClosure.slot
#check @BPSW.MomentClosure.not_correct_ss
#print axioms BPSW.MomentClosure.levels
#print axioms BPSW.MomentClosure.estimate
#print axioms BPSW.MomentClosure.bound
#print axioms BPSW.MomentClosure.wide
#print axioms BPSW.MomentClosure.slot
#print axioms BPSW.MomentClosure.not_correct_ss
