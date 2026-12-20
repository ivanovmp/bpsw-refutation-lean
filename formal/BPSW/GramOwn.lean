import BPSW.GramEnds
import BPSW.MinorPlain

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramOwn


open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

open GramEnds MinorActualDegree MinorNetwork
open MinorFreshSlotsCore (fresh)
open MinorSwapMean (ave splice)
open MinorOneCode (slots_sub code_on)
open MinorOrbit (sqNorm)
variable {r : Draw d} {x y : Index} {w : Choice d} {f : Family d}

noncomputable def value (d : Data) (r : Draw d) (f : Family d) (x : Index) :=
  ave (fresh (d.r x.2)) (f (site d r x))

theorem retained (hx : x ∈ ends d t r) (v : Choice d)
    (ho : observed (site d r x) (splice (fresh (d.r x.2)) w v)) :
    observed (r.2,x.1) w := by
  intro i j
  have hn : (r.2 j i).val ∉ fresh (d.r x.2) := by
    intro h
    obtain ⟨k,hk⟩ := MinorFreshSlotsCore.mem_fresh.mp h
    have hi : i = k := by
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
        i.property k.property hne) (r.2 j i).property
        (show (r.2 j i).val ∈ d.P k.val by rw [hk]; exact (d.r x.2 k).property)
    subst k
    exact (GramEnds.mem.mp hx).2.2 i j (Subtype.ext hk)
  have hs : (index r.2 i j).val ∈ MinorInitialSupport.slots (site d r x).1 := by
    simp only [site,MinorFreshSlotsCore.fill]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩)
  have h := code_on ho (index r.2 i j) hs
  have hh : splice (fresh (d.r x.2)) w v (index r.2 i j) = w (index r.2 i j) :=
    if_neg hn
  exact hh.symm.trans h

theorem support (hf : Good d t f) (hx : x ∈ ends d t r)
    (hne : value d r f x w ≠ 0) : x ∈ seen d t r w := by
  refine holds.mpr ⟨hx,?_⟩
  by_contra h
  apply hne
  unfold value ave
  rw [Finset.sum_eq_zero,zero_div]
  intro v _
  by_contra hn
  exact h (retained hx v (hf.1 _ (GramEnds.mem.mp hx).2.1 _ hn))

theorem bound (hf : Good d t f) (hx : x ∈ ends d t r) :
    sqNorm (value d r f x) ≤ (1/(↑(2^d.y:ℕ):ℝ))*sqNorm (f (site d r x)) := by
  have hsub : fresh (d.r x.2) ⊆ MinorInitialSupport.slots (site d r x).1 := by
    simp only [site,MinorFreshSlotsCore.fill]
    exact Finset.subset_union_right
  have htag := (GramEnds.mem.mp hx).1.2
  have hw := MinorFreshSlotsCore.weight d.hf (le_trans (by decide) d.hg) (d.r x.2)
  rw [d.sec _ htag] at hw
  have hy : 2^d.y ≤ x.2 := (PairTags.bounds d.hf d.hg _ _ htag).2.1
  have hw' := hw.trans (one_div_le_one_div_of_le
    (by positivity : 0 < (↑(2^d.y:ℕ):ℝ)) (by exact_mod_cast hy))
  refine (MinorOwnMean.bound (hsub.trans (slots_sub d _))
    (MinorOneCode.patternAt d (site d r x)) _ ?_).trans
      (mul_le_mul_of_nonneg_right hw' (MinorDifference.squared _))
  exact fun w hw p hp => code_on (hf.1 _ (GramEnds.mem.mp hx).2.1 w hw) p (hsub hp)

end BPSW.GramOwn

#check @BPSW.GramOwn.retained
#check @BPSW.GramOwn.support
#check @BPSW.GramOwn.bound
#print axioms BPSW.GramOwn.retained
#print axioms BPSW.GramOwn.support
#print axioms BPSW.GramOwn.bound
