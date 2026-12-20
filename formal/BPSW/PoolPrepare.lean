import BPSW.PoolTransfer
import BPSW.PoolPrefix
import BPSW.PoolRestrict
import BPSW.PoolRates

set_option Elab.async false
set_option maxHeartbeats 750000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidDesign BPSW.PaidFamily BPSW.HitPool
open BPSW.PoolCoins BPSW.PoolTrim BPSW.PoolSmoothed

namespace BPSW.PoolPrepare

variable {X t R : ℕ} {f : Family X} {G : ℝ}

structure Outcome (f : Family X) (t : ℕ) (G : ℝ) where
  g : Family X
  sub : g.W ⊆ f.W
  size : 3*f.W.card ≤ 4*g.W.card
  high : g.S ⊆ f.S
  pivot : ℕ
  old : pivot ∈ g.W
  paid : PoolRestrict.paid g ⊆ PoolRestrict.paid f ∪ labels f pivot
  support : ∀ i : ↥g.W, PaidDesign.support g i ⊆ labels f i.val
  F : Finset ↥g.W
  count : F.card = t
  empty : ∀ i ∈ F, PaidDesign.support g i = ∅
  freq : ∀ r : ℕ, (links (all g) (PaidDesign.support g) r:ℝ)*r ≤ 2*G*g.W.card
  overlap : HitPool.overlap (all g) (PaidDesign.support g) ≤ weight f.W (labels f)
  energy : PoolCoins.energy (all g) (PaidDesign.support g) ≤ PoolCoins.energy f.W (labels f)


theorem prepare (hg : 0 < G) (hc : 4*weight f.W (labels f) ≤ G*(f.W.card:ℝ)^2)
    (ht : 0 < t) (hR : 0 < R) (hn : 4*(t*R) ≤ 3*f.W.card)
    (hr : ∀ i ∈ f.W, modulus (labels f i) ≤ R) :
    Nonempty (Outcome f t G) := by
  have hp (i : ℕ) (_hi : i ∈ f.W) : Primes (labels f i) :=
    fun r h => (f.carries r (Finset.mem_inter.mp h).2).1
  have pos := Finset.card_pos.mpr f.nonempty
  have hw (i) (hi : i ∈ f.W) (r) (he : r ∈ labels f i) := (hp i hi r he).pos
  obtain ⟨U,hu,hs,hfreq⟩ := trim pos hw hg hc
  obtain ⟨F,hF,hcF,i,hi,he⟩ := PoolPrefix.common (labels f)
    (fun j hj => hp j (hu hj)) (fun j hj => hr j (hu hj)) ht hR
    (by omega : t*R ≤ U.card)
  have hU : U.Nonempty := ⟨i,hF hi⟩
  let B := labels f i
  let g := PoolRestrict.keep f hu hU B
  obtain ⟨F',hF',heng⟩ := PoolRestrict.fixed f hu hU B hF he
  have hsup := PoolRestrict.support_sub f hu hU B
  refine ⟨⟨g,hu,hs,PoolRestrict.sub f hu hU B,i,hF hi,PoolRestrict.paid_sub f hu hU B,
    hsup,F',hF'.trans hcF,heng,?_,PoolTransfer.overlap_le hu hsup hw,
    PoolTransfer.energy_le hu hsup⟩⟩
  exact fun r => le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (PoolTransfer.links_le hsup r)) (Nat.cast_nonneg r)) (hfreq r)

end BPSW.PoolPrepare

#check @BPSW.PoolPrepare.prepare
#print axioms BPSW.PoolPrepare.prepare
