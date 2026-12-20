import BPSW.ArcEstimate
import BPSW.ArcNodes

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcCell


open BPSW.ArcSums BPSW.PairOverlap BPSW.ArcNodes

def request (b N Y : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∃ G : ℕ, ∃ _ : NeZero G, 2*Y < G ∧ ∃ U : Finset (ZMod G),
    (U.card:ℝ)/G ≤ 5*(b:ℝ)^192/Y ∧
    ‖total U Y (A ×ˢ A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8 ∧
    ‖total (Finset.univ \ U) Y (good A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 4

variable {G Y H V k N b : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

theorem standard [NeZero G] (hb : 1 ≤ b) (hY : 0 < Y) (hG : 2*Y < G)
    (h : let U := major (b^64) (b^64) Y G
         ‖total U Y (A ×ˢ A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8 ∧
         ‖total (Finset.univ \ U) Y (good A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 4) :
    request b N Y A S T D B := by
  refine ⟨G,inferInstance,hG,major (b^64) (b^64) Y G,?_,h⟩
  have hp := Nat.one_le_pow 64 b hb
  refine (ArcNodes.bound hY hp hp (by omega : Y ≤ G)).trans_eq ?_
  push_cast
  ring

theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b) (hY : 0 < Y) (hk : 2 ≤ k)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (he : request b N Y A S T D B) :
    PairEnergy.main A S T D B ≤ (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  obtain ⟨G,hG,hg,U,hc,h1,h2⟩ := he
  exact ArcEstimate.bound U hb hN hY hk hg ha hs ht hv hx hd hu hc h1 h2

end BPSW.ArcCell

#check @BPSW.ArcCell.standard
#check @BPSW.ArcCell.bound
#print axioms BPSW.ArcCell.standard
#print axioms BPSW.ArcCell.bound
