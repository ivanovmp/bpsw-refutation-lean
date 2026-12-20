import BPSW.PairDivisors

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairFiber


open BPSW.PairDivisors

noncomputable def F (S T : Finset ℕ) (D B : ℕ → ℝ) (a l : ℕ) :=
  ∑ u ∈ S, ∑ v ∈ T, if u*v = 1+a*l then D u * B v else 0

variable {S T : Finset ℕ} {D B : ℕ → ℝ} {a l u J R : ℕ} {C : ℝ}

theorem swap (S T : Finset ℕ) (D B : ℕ → ℝ) (a l : ℕ) :
    F S T D B a l = F T S B D a l := by
  rw [F,F,Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
    by rw [mul_comm u v,mul_comm (D u)]

private theorem row (h : ∀ v ∈ T, |D u * B v| ≤ C) (hu : 1 ≤ u) (hc : 0 ≤ C) (a l : ℕ) :
    |∑ v ∈ T, if u*v = 1+a*l then D u * B v else 0| ≤
      C * (if u ∣ 1+a*l then 1 else 0) := by
  by_cases hx : ∃ v ∈ T, u*v = 1+a*l
  · obtain ⟨v,hv,he⟩ := hx
    rw [Finset.sum_eq_single_of_mem v hv,if_pos he,if_pos (show u ∣ 1+a*l from ⟨v,he.symm⟩),mul_one]
    · exact h v hv
    · exact fun w _ hn => if_neg fun h' => hn (Nat.eq_of_mul_eq_mul_left hu (h'.trans he.symm))
  rw [Finset.sum_eq_zero fun v hv => if_neg fun he => hx ⟨v,hv,he⟩,abs_zero]
  split <;> simp [hc]

theorem point (h : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ C)
    (hs : S ⊆ Finset.Icc 1 R) (hc : 0 ≤ C) (a l : ℕ) :
    |F S T D B a l| ≤ C * hits S a l := by
  rw [F,hits,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu =>
    row (h u hu) (Finset.mem_Icc.mp (hs hu)).1 hc a l)

theorem bound (h : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ C)
    (hs : S ⊆ Finset.Icc 1 R) (hc : 0 ≤ C) (hr : R^2 ≤ J) (a : ℕ) :
    (∑ l ∈ Finset.Icc 1 J, (F S T D B a l)^2) ≤ C^2 * (2*J*(1+Real.log J)^4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PairDivisors.bound hr hs a) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_pow,← sq_abs (F S T D B a l)]
  exact pow_le_pow_left₀ (abs_nonneg _) (point h hs hc a l) _

end BPSW.PairFiber

#check @BPSW.PairFiber.swap
#check @BPSW.PairFiber.point
#check @BPSW.PairFiber.bound
#print axioms BPSW.PairFiber.swap
#print axioms BPSW.PairFiber.point
#print axioms BPSW.PairFiber.bound
