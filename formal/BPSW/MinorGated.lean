import BPSW.MinorSix

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorGated


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

variable (I J : World P → Prop) (S T : Finset ℕ) (f g : World P → ℂ)

noncomputable def part (w : World P) := if I w ∧ J w then ave S f w else 0
noncomputable def tail (w : World P) := if I w ∧ J w then (f - ave S f) w else 0

theorem hold (hf : ∀ w, f w ≠ 0 → I w)
    (hi : ∀ w v, I (splice S w v) ↔ I w) :
    ∀ w, ave S f w ≠ 0 → I w := by
  intro w hw
  by_contra hn
  apply hw
  have hz (v : World P) : f (splice S w v) = 0 := by
    by_contra hv
    exact hn ((hi w v).mp (hf _ hv))
  simp [ave,hz]

theorem remove (hf : ∀ w, f w ≠ 0 → I w) (hg : ∀ w, g w ≠ 0 → J w) :
    pair (fun w => if I w ∧ J w then f w else 0)
      (fun w => if J w ∧ I w then g w else 0) = pair f g := by
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hi : I w
  · by_cases hj : J w
    · simp [hi,hj]
    · simp [hj,show g w = 0 from Classical.byContradiction fun hn => hj (hg w hn)]
  simp [hi,show f w = 0 from Classical.byContradiction fun hn => hi (hf w hn)]

theorem together :
    part I J S f + tail I J S f = fun w => if I w ∧ J w then f w else 0 := by
  funext w
  by_cases h : I w ∧ J w
  · simp only [part,tail,Pi.add_apply,Pi.sub_apply,if_pos h]
    abel
  · simp only [part,tail,Pi.add_apply,if_neg h,add_zero]

theorem split (hf : ∀ w, f w ≠ 0 → I w) (hg : ∀ w, g w ≠ 0 → J w)
    (hi : ∀ w v, I (splice S w v) ↔ I w) (hj : ∀ w v, J (splice T w v) ↔ J w) :
    pair f g = pair (ave T f) (ave S g) +
      (pair (tail I J S f) (part J I T g) + pair (part I J S f) (tail J I T g) +
       pair (tail I J S f) (tail J I T g)) := by
  have e1 : pair (part I J S f + tail I J S f) (part J I T g + tail J I T g) =
      pair f g := by rw [together,together,remove I J f g hf hg]
  have e2 : pair (part I J S f) (part J I T g) = pair (ave T f) (ave S g) :=
    (remove I J _ _ (hold I S f hf hi) (hold J T g hg hj)).trans (swap S T f g)
  rw [← e1,← e2]
  simp only [pair,Pi.add_apply,map_add,add_mul,mul_add,Finset.sum_add_distrib]
  abel

end BPSW.MinorGated

#check @BPSW.MinorGated.hold
#check @BPSW.MinorGated.remove
#check @BPSW.MinorGated.together
#check @BPSW.MinorGated.split
#print axioms BPSW.MinorGated.hold
#print axioms BPSW.MinorGated.remove
#print axioms BPSW.MinorGated.together
#print axioms BPSW.MinorGated.split
