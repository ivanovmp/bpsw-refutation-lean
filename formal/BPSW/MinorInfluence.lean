import BPSW.MinorDifference

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorInfluence


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorDifference

def Degree : ℕ → Finset ℕ → (World P → ℂ) → Prop
  | 0, S, f => ∀ p ∈ S, Q p f = 0
  | D+1, S, f => ∀ p ∈ S, Degree D (S.erase p) (Q p f)

noncomputable def total (S : Finset ℕ) (f : World P → ℂ) := ∑ p ∈ S, Q p f
noncomputable def cost (S : Finset ℕ) (f : World P → ℂ) := ∑ p ∈ S, sqNorm (Q p f)

theorem first (S : Finset ℕ) (f : World P → ℂ) :
    pair f (total S f) = (cost S f:ℂ) := by
  simp only [total,cost,pair_sum,MinorDifference.diagonal,Complex.ofReal_sum]

theorem second (S : Finset ℕ) (f : World P → ℂ) :
    sqNorm (total S f) = cost S f + ∑ p ∈ S, cost (S.erase p) (Q p f) := by
  apply Complex.ofReal_injective
  rw [← pair_self,total,sum_pair,Complex.ofReal_add,cost,Complex.ofReal_sum,
    Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [pair_sum,← Finset.add_sum_erase _ _ hp]
  simp only [cross,projection,cost,Complex.ofReal_sum]

theorem bound {D : ℕ} {S : Finset ℕ} {f : World P → ℂ} (h : Degree D S f) :
    cost S f ≤ (D:ℝ)*sqNorm f := by
  induction D generalizing S f with
  | zero =>
    rw [Nat.cast_zero,zero_mul,cost]
    apply le_of_eq
    exact Finset.sum_eq_zero fun p hp => by simp [h p hp,sqNorm]
  | succ D ih =>
    have hn : sqNorm (total S f) ≤ (D+1:ℕ)* (cost S f:ℝ) := by
      rw [second,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((D:ℝ)*_)]
      refine add_le_add le_rfl ?_
      rw [cost,Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => ih (h p hp)
    have hp : 0 ≤ cost S f := Finset.sum_nonneg fun _ _ => squared _
    rcases hp.eq_or_lt with hz | hz
    · rw [← hz]
      exact mul_nonneg (by positivity) (squared _)
    have hc := (MinorDifference.cs f (total S f)).trans (mul_le_mul_of_nonneg_left hn (squared f))
    rw [first,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,sq,← mul_assoc,
      mul_comm (sqNorm f)] at hc
    exact le_of_mul_le_mul_right hc hz

end BPSW.MinorInfluence

#check @BPSW.MinorInfluence.first
#check @BPSW.MinorInfluence.second
#check @BPSW.MinorInfluence.bound
#print axioms BPSW.MinorInfluence.first
#print axioms BPSW.MinorInfluence.second
#print axioms BPSW.MinorInfluence.bound
