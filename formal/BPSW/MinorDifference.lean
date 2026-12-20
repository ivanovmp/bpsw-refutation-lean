import BPSW.MinorSwapMean

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDifference


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

noncomputable def Q (p : ℕ) (f : World P → ℂ) := f - ave {p} f

theorem commute (p q : ℕ) (f : World P → ℂ) : Q p (Q q f) = Q q (Q p f) := by
  rw [Q,Q,Q,Q,MinorSwapMean.sub,MinorSwapMean.sub,compose,compose,Finset.union_comm]
  abel

theorem adjoint (p : ℕ) (f g : World P → ℂ) : pair (Q p f) g = pair f (Q p g) := by
  have he := MinorSwapMean.self {p} f g
  simp only [pair,Q,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib] at he ⊢
  rw [he]

theorem projection (p : ℕ) (f : World P → ℂ) : Q p (Q p f) = Q p f := by
  rw [Q,Q,MinorSwapMean.sub,compose,Finset.union_idempotent,sub_self,sub_zero]

theorem pair_self (f : World P → ℂ) : pair f f = (sqNorm f:ℂ) := by
  simp only [pair,sqNorm,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

theorem pair_sum (S : Finset ℕ) (f : World P → ℂ) (g : ℕ → World P → ℂ) :
    pair f (∑ p ∈ S, g p) = ∑ p ∈ S, pair f (g p) := by
  simp only [pair,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_pair (S : Finset ℕ) (f : ℕ → World P → ℂ) (g : World P → ℂ) :
    pair (∑ p ∈ S, f p) g = ∑ p ∈ S, pair (f p) g := by
  simp only [pair,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem squared (f : World P → ℂ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cs (f g : World P → ℂ) : ‖pair f g‖^2 ≤ sqNorm f * sqNorm g := by
  simpa only [MinorAction.form,MinorAction.energy,Complex.ofReal_one,one_mul,pair,sqNorm] using
    MinorAction.cs (show (0:ℝ) ≤ 1 from zero_le_one) Finset.univ f g

theorem diagonal (p : ℕ) (f : World P → ℂ) : pair f (Q p f) = (sqNorm (Q p f):ℂ) := by
  rw [← pair_self,adjoint,projection]

theorem cross (p q : ℕ) (f : World P → ℂ) :
    pair (Q p f) (Q q f) = (sqNorm (Q q (Q p f)):ℂ) := by
  rw [← diagonal,adjoint,adjoint,commute q p,projection]

end BPSW.MinorDifference

#check @BPSW.MinorDifference.commute
#check @BPSW.MinorDifference.adjoint
#check @BPSW.MinorDifference.projection
#check @BPSW.MinorDifference.pair_self
#check @BPSW.MinorDifference.pair_sum
#check @BPSW.MinorDifference.sum_pair
#check @BPSW.MinorDifference.squared
#check @BPSW.MinorDifference.cs
#check @BPSW.MinorDifference.diagonal
#check @BPSW.MinorDifference.cross
#print axioms BPSW.MinorDifference.commute
#print axioms BPSW.MinorDifference.adjoint
#print axioms BPSW.MinorDifference.projection
#print axioms BPSW.MinorDifference.pair_self
#print axioms BPSW.MinorDifference.pair_sum
#print axioms BPSW.MinorDifference.sum_pair
#print axioms BPSW.MinorDifference.squared
#print axioms BPSW.MinorDifference.cs
#print axioms BPSW.MinorDifference.diagonal
#print axioms BPSW.MinorDifference.cross
