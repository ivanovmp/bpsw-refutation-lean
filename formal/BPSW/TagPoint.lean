import BPSW.TagDyad
import BPSW.TagExpand

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagPoint


open BPSW.TagChoice BPSW.TagRemoval BPSW.TagDyad BPSW.MarkLoss

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {b z : ℕ} {G : ℕ → ℝ}

theorem identity (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l) (hz : 1 ≤ z) (hu : z < 2^b)
    (D B : ℝ) :
    G z * Z I P z * D * B =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), G l / L I P l *
        ∑ f : Tags I P, if matchAt (product f) z y l then D*B else 0 := by
  rw [TagExpand.formula hp hd,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs =>
    arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range b)]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans ?_ ((TagDyad.sum (TagChoice.positive hp f) hz hu
    (fun l => G l / L I P l * (D*B))).trans ?_)
  · by_cases hf : product f ∣ z
    · rw [if_pos hf,if_pos hf]
      have he := hg f (z / product f)
      rw [Nat.mul_div_cancel' hf] at he
      rw [he]
      ring
    simp [hf]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_ite,mul_zero]

end BPSW.TagPoint

#check @BPSW.TagPoint.identity
#print axioms BPSW.TagPoint.identity
