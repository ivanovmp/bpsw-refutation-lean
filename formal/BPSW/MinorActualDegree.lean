import BPSW.MinorNetwork
import BPSW.MinorVectorDegree
import BPSW.MinorFreshSlots

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorActualDegree


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

abbrev Family (d : Data) := Site d → Choice d → ℂ
def rest (d : Data) (a : Site d) := pool d.I d.P \ slots a.1

def Good (d : Data) (t : Point) (f : Family d) :=
  (∀ a ∈ space d t, ∀ w, f a w ≠ 0 → observed a w) ∧
  (∑ a ∈ space d t, MinorInfluence.cost (rest d a) (f a)) ≤
    (8000*(d.b:ℝ))*MinorOrbit.size (graph d t) f

theorem stable (d : Data) (t : Point) : Stable (graph d t) (rest d) := by
  intro a p hp w v
  change observed a (splice {p} w v) ↔ observed a w
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hn : (index a.1 i j).val ≠ p := by
    intro h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr
      ⟨(j,i),Finset.mem_univ _,h⟩)
  simp only [splice,Finset.mem_singleton,if_neg hn]

theorem budget (d : Data) (t : Point) : Budget (graph d t) (rest d) 8000 := by
  intro e _
  refine le_trans (Finset.card_le_card ?_) ((MinorFreshSlots.card_le d.r e).trans_eq d.hf.card)
  change ((pool d.I d.P \ slots (source d.r e).1) \ (pool d.I d.P \ slots (target d.r e).1)) ⊆ _
  intro p hp
  simp only [Finset.mem_sdiff] at hp ⊢
  tauto

theorem good (d : Data) (t : Point) {j : ℕ} (hj : j ≤ l d+1) :
    Good d t (vec (graph d t) j) := by
  constructor
  · intro a _ w hw
    by_contra hn
    exact hw (inactive (graph d t) (x:=a) (w:=w) hn j)
  have h := influence (graph d t) (rest d) (stable d t) (budget d t) j
  have h0 : 2^14 ≤ d.b := le_trans (by decide) d.hb
  have h1 := (MinorPower.sizes h0).2.2.2.2.2.1
  have h2 := (MinorCase.len d).2
  have hj' : j ≤ d.b := by omega
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 8000 hj')
    (MinorDecay.nonneg _ _))

end BPSW.MinorActualDegree

#check @BPSW.MinorActualDegree.stable
#check @BPSW.MinorActualDegree.budget
#check @BPSW.MinorActualDegree.good
#print axioms BPSW.MinorActualDegree.stable
#print axioms BPSW.MinorActualDegree.budget
#print axioms BPSW.MinorActualDegree.good
