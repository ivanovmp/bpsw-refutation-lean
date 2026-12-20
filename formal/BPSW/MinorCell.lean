import BPSW.ArcTask
import BPSW.PairTags

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorCell


open BPSW.ArcSplit BPSW.ArcSums BPSW.PairTags BPSW.BandFamily
variable {G : ℕ} [NeZero G]

def Rough (W : ℕ) (u : ℕ) : Prop :=
  ∀ d : ℕ, (∀ q : ℕ, q.Prime → q ∣ d → q ≤ W) → u.Coprime d

structure Box (b N k v y L V : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) : Prop where
  hx : 2*N = 2^b
  vlow : v^4 ≤ b
  vhigh : b < (v+1)^4
  ylow : b ≤ y^10
  yhigh : y+3 ≤ v
  vk : v ≤ k
  long : 2^(2*k)*V ≤ L
  short : 2^k ≤ V
  low : N ≤ 2*(L*V)
  high : L*V ≤ N
  left : S ⊆ Finset.Ioc L (2*L)
  right : T ⊆ Finset.Ioc V (2*V)
  inside : ∀ u ∈ S, ∀ n ∈ T, N < u*n ∧ u*n ≤ 2*N
  size : ∀ u ∈ S, ∀ n ∈ T, |D u * B n| ≤ (b:ℝ)^4
  roughL : ∀ u ∈ S, D u ≠ 0 → Rough (2^v) u
  roughR : ∀ n ∈ T, B n ≠ 0 → Rough (2^v) n

def Test (J b k : ℕ) : Prop :=
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N v L V S T D B, Box b N k v y L V S T D B →
    ArcTask.minor b N (2^y) (tags I P y) S T D B

theorem swap_value (U : Finset (ZMod G)) (Y : ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) (a b : ℕ) :
    value U Y S T D B a b = value U Y T S B D a b := by
  unfold value
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm u n,mul_comm v m,mul_comm (D u),mul_comm (D v)]

theorem swap_total (U : Finset (ZMod G)) (Y : ℕ) (E : Finset (ℕ × ℕ))
    (S T : Finset ℕ) (D B : ℕ → ℝ) :
    total U Y E S T D B = total U Y E T S B D :=
  Finset.sum_congr rfl fun _ _ => swap_value _ _ _ _ _ _ _ _

theorem orient {J b k N v y H V : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ}
    {D B : ℕ → ℝ} (h : Test J b k) (hf : Family J b I P) (ha : (tags I P y).Nonempty)
    (hx : 2*N = 2^b) (hvl : v^4 ≤ b) (hvu : b < (v+1)^4)
    (hyl : b ≤ y^10) (hyu : y+3 ≤ v) (hvk : v ≤ k)
    (hh : 2^k ≤ H) (hv : 2^k ≤ V) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hl : N ≤ 2*H*V) (hu : H*V ≤ N)
    (hS : S ⊆ Finset.Ioc H (2*H)) (hT : T ⊆ Finset.Ioc V (2*V))
    (hi : ∀ u ∈ S, ∀ n ∈ T, N < u*n ∧ u*n ≤ 2*N)
    (hd : ∀ u ∈ S, ∀ n ∈ T, |D u * B n| ≤ (b:ℝ)^4)
    (hd' : ∀ u ∈ S, D u ≠ 0 → Rough (2^v) u)
    (hb' : ∀ n ∈ T, B n ≠ 0 → Rough (2^v) n) :
    ArcTask.minor b N (2^y) (tags I P y) S T D B := by
  rw [mul_assoc] at hl
  rcases hs with hs | hs
  · unfold ArcTask.minor
    rw [swap_total]
    refine h I P hf y ha N v V H T S B D
      ⟨hx,hvl,hvu,hyl,hyu,hvk,hs,hh,by rwa [mul_comm V],by rwa [mul_comm V],
       hT,hS,?_,?_,hb',hd'⟩
    · intro n hn u hu'
      rw [mul_comm n]
      exact hi u hu' n hn
    · intro n hn u hu'
      rw [mul_comm (B n)]
      exact hd u hu' n hn
  exact h I P hf y ha N v H V S T D B
    ⟨hx,hvl,hvu,hyl,hyu,hvk,hs,hv,hl,hu,hS,hT,hi,hd,hd',hb'⟩

end BPSW.MinorCell

#check @BPSW.MinorCell.swap_value
#check @BPSW.MinorCell.swap_total
#check @BPSW.MinorCell.orient
#print axioms BPSW.MinorCell.swap_value
#print axioms BPSW.MinorCell.swap_total
#print axioms BPSW.MinorCell.orient
