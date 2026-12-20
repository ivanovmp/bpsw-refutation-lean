import BPSW.MarginCut

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairPartition


open BPSW.MarginCut

def indices (b k : ℕ) := Finset.Ico k (b/2-k) ∪ Finset.Ico (b/2+k) (b-k-1)

variable {a b k : ℕ}

theorem telescope (f : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g) (hab : a ≤ b) :
    (∑ u ∈ Finset.Ioc (g a) (g b), f u) =
      ∑ i ∈ Finset.Ico a b, ∑ u ∈ Finset.Ioc (g i) (g (i+1)), f u := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (hg hab) (hg (Nat.le_succ b)),
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.sum_Ico_succ_top hab,ih]

private theorem disj (b k : ℕ) :
    Disjoint (Finset.Ico k (b/2-k)) (Finset.Ico (b/2+k) (b-k-1)) := by
  simp only [Finset.disjoint_left,Finset.mem_Ico]
  omega

theorem dyads (f : ℕ → ℝ) (hk : 2*k+2 ≤ b/2) :
    (∑ u ∈ Finset.Icc 1 (2^b) \ lost b k, f u) =
      ∑ i ∈ indices b k, ∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), f u := by
  have hg : Monotone fun i : ℕ => (2:ℕ)^i := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have h1 := hg (by omega : k ≤ b/2-k)
  have h2 := hg (by omega : b/2-k ≤ b/2+k)
  have h3 := hg (by omega : b/2+k ≤ b-k-1)
  have h4 := hg (by omega : b-k-1 ≤ b)
  dsimp only at h1 h2 h3 h4
  have he : Finset.Icc 1 (2^b) \ lost b k =
      Finset.Ioc (2^k) (2^(b/2-k)) ∪ Finset.Ioc (2^(b/2+k)) (2^(b-k-1)) := by
    ext x
    simp only [lost,Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
    have hp : (0:ℕ) < 2^k := by positivity
    omega
  rw [he,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le h2),indices,
    Finset.sum_union (disj b k)]
  exact congrArg₂ (· + ·) (telescope f _ hg (by omega : k ≤ b/2-k))
    (telescope f _ hg (by omega : b/2+k ≤ b-k-1))

theorem card (b k : ℕ) : (indices b k).card ≤ b := by
  rw [indices,Finset.card_union_of_disjoint
    (disj b k),Nat.card_Ico,Nat.card_Ico]
  omega

end BPSW.StairPartition

#check @BPSW.StairPartition.telescope
#check @BPSW.StairPartition.dyads
#check @BPSW.StairPartition.card
#print axioms BPSW.StairPartition.telescope
#print axioms BPSW.StairPartition.dyads
#print axioms BPSW.StairPartition.card
