import BPSW.PairLcm
import BPSW.PairClass

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairDivisors


noncomputable def hits (S : Finset ℕ) (a l : ℕ) : ℝ :=
  ∑ u ∈ S, if u ∣ 1+a*l then (1:ℝ) else 0

variable {S : Finset ℕ} {R J : ℕ}

theorem bound (hr : R^2 ≤ J) (hs : S ⊆ Finset.Icc 1 R) (a : ℕ) :
    (∑ l ∈ Finset.Icc 1 J, hits S a l ^ 2) ≤ 2*J*(1+Real.log J)^4 := by
  let F (u v l : ℕ) := if u.lcm v ∣ 1+a*l then (1:ℝ) else 0
  have he (l : ℕ) : hits S a l ^ 2 = ∑ u ∈ S, ∑ v ∈ S, F u v l := by
    rw [sq,hits,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u ∣ 1+a*l <;> by_cases h' : v ∣ 1+a*l <;> simp [F,Nat.lcm_dvd_iff,h,h']
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PairLcm.bound hr hs) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp (PairLcm.range hr (hs hu) (hs hv))
  exact PairClass.bound hl hh

end BPSW.PairDivisors

#check @BPSW.PairDivisors.bound
#print axioms BPSW.PairDivisors.bound
