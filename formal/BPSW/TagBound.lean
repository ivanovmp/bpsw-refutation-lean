import BPSW.TagRect
import BPSW.TagPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagBound


open BPSW.TagChoice BPSW.TagRemoval BPSW.TagRect BPSW.MarkLoss

def Energy (N b : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) : Prop :=
  ∀ y ∈ Finset.range b,
    (∑ l ∈ Finset.Icc 1 (2*N/2^y), (vector I P S T D B y l)^2) ≤
      (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {N b : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

theorem bound (hb : 0 < b) (hN : 2*N = 2^b) (ha : 0 ≤ A)
    (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v-1 ∧ u*v-1 < 2^b)
    (hf : ∀ u ∈ S, ∀ v ∈ T, |G (u*v-1)| ≤ A)
    (he : Energy N b I P S T D B) :
    |∑ u ∈ S, ∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v| ≤
      (b:ℝ)*(2*(N:ℝ)*A/(b:ℝ)^5) := by
  rw [TagRect.identity hp hd hg hu,← hN]
  have hv (y : ℕ) (hy : y ∈ Finset.range b) :=
    TagPrice.bound (fun l => G l / L I P l) (vector I P S T D B y) hb
      (by positivity : 0 < (2:ℕ)^y) ha (fun _ _ h => TagRect.support hg hf h) (he y hy)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end BPSW.TagBound

#check @BPSW.TagBound.bound
#print axioms BPSW.TagBound.bound
