import BPSW.TagPoint

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagRect


open BPSW.TagChoice BPSW.TagRemoval BPSW.TagDyad BPSW.MarkLoss

noncomputable def vector (I : Finset ℕ) (P : ℕ → Finset ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) (y l : ℕ) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ f : Tags I P,
    if matchAt (product f) (u*v-1) y l then D u * B v else 0

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {b y l : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

private theorem swap (U V : Finset ℕ) (W : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W v, f u v w) =
      ∑ v ∈ V, ∑ w ∈ W v, ∑ u ∈ U, f u v w := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

theorem identity (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v-1 ∧ u*v-1 < 2^b) (D B : ℕ → ℝ) :
    (∑ u ∈ S, ∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v) =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), G l / L I P l *
        vector I P S T D B y l := by
  let F (u v y l : ℕ) := G l / L I P l *
    ∑ f : Tags I P, if matchAt (product f) (u*v-1) y l then D u * B v else 0
  let W (y : ℕ) := Finset.Icc 1 (2^b/2^y)
  have he (u : ℕ) (hu' : u ∈ S) :
      (∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v) =
        ∑ y ∈ Finset.range b, ∑ l ∈ W y, ∑ v ∈ T, F u v y l := by
    refine Eq.trans ?_ (swap T (Finset.range b) W (F u))
    exact Finset.sum_congr rfl fun v hv =>
      TagPoint.identity hp hd hg (hu u hu' v hv).1 (hu u hu' v hv).2 _ _
  rw [Finset.sum_congr rfl he,swap S (Finset.range b) W (fun u y l => ∑ v ∈ T, F u v y l)]
  simp only [F,W,vector,Finset.mul_sum]

theorem support (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, |G (u*v-1)| ≤ A)
    (hv : vector I P S T D B y l ≠ 0) : |G l / L I P l| ≤ A := by
  have hh : |G l| ≤ A := by
    by_contra hn
    refine hv (Finset.sum_eq_zero fun u h => Finset.sum_eq_zero fun v h' =>
      Finset.sum_eq_zero fun f _ => if_neg ?_)
    intro hx
    apply hn
    rw [← hg f l,hx.2]
    exact hu u h v h'
  have hl := TagRemoval.one_le I P l
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hl)]
  exact (div_le_self (abs_nonneg _) hl).trans hh

end BPSW.TagRect

#check @BPSW.TagRect.identity
#check @BPSW.TagRect.support
#print axioms BPSW.TagRect.identity
#print axioms BPSW.TagRect.support
