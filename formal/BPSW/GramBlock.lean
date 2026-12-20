import BPSW.GramJoin

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramBlock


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

open MinorEdgeWeights (links)
open MinorEdgeSplit (own clean)
open MinorArrowReverse (rev)
open GramBasis (num)
open GramOwn (value)
open scoped ComplexConjugate
variable {e : Edge d} {g : Family d}

open GramJoin (src dst arrow group pairs OK)
open GramCoprime (kernel)

noncomputable def term (d : Data) (t : Point) (f g : Family d) (e : Edge d) :=
  (graph d t).k e * MinorOrbit.pair (own d f e) (own d g (rev e))

noncomputable def atWorld (d : Data) (r : Draw d) (f g : Family d) (w : Choice d)
    (z : Index × Index) :=
  conj (value d r f z.1 w) *
    MinorKernel.κ d.b (2^d.y) (num (total r.2) z.1.1 z.2.1-z.1.2+z.2.2) *
      value d r g z.2 w

noncomputable def block (d : Data) (t : Point) (r : Draw d) (f g : Family d) (w : Choice d) :=
  ∑ x ∈ seen d t r w, ∑ y ∈ seen d t r w,
    conj (value d r f x w)*kernel d (total r.2) x y*value d r g y w

theorem fixed (d : Data) (t : Point) (r : Draw d) (f g : Family d) (z : Index × Index) :
    term d t f g (arrow r z.1 z.2) =
      (MinorGraph.rate d.i r:ℂ) * ∑ w, atWorld d r f g w z := by
  change ((MinorGraph.rate d.i r:ℂ) *
    MinorKernel.κ d.b (2^d.y) (num (total r.2) z.1.1 z.2.1-z.1.2+z.2.2)) *
      (∑ w, conj (value d r f z.1 w) * value d r g z.2 w) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by unfold atWorld; ring

theorem worlds (hr : Allowed d r) (hf : Good d t f) (hg : Good d t g) (w : Choice d) :
    (∑ z ∈ pairs d t r, atWorld d r f g w z) = block d t r f g w := by
  let S := seen d t r w ×ˢ seen d t r w
  have hsub : S ⊆ ends d t r ×ˢ ends d t r :=
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [pairs,Finset.sum_filter]
  refine Eq.trans (Finset.sum_subset hsub ?_).symm ?_
  · intro z hz hn
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    split
    · by_cases h : value d r f z.1 w = 0
      · simp [atWorld,h]
      by_cases h' : value d r g z.2 w = 0
      · simp [atWorld,h']
      exact (hn (Finset.mem_product.mpr ⟨GramOwn.support hf hx h,GramOwn.support hg hy h'⟩)).elim
    · rfl
  · unfold S block
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hd := common hr hx hy
    simp only [OK,hd,true_and,atWorld,kernel,GramTagLift.raw]
    by_cases hc : y.2.Coprime x.2
    · rw [if_pos hc]
      by_cases hw : |num (total r.2) x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
      · rw [if_pos hw,if_pos (And.intro hc hw)]
      · rw [if_neg hw,if_neg (fun h => hw h.2),mul_zero,zero_mul]
    · rw [if_neg hc,if_neg (fun h => hc h.1),mul_zero,zero_mul]

theorem identity (hr : Allowed d r) (hf : Good d t f) (hg : Good d t g) :
    (∑ e ∈ group d t r, term d t f g e) =
      (MinorGraph.rate d.i r:ℂ) * ∑ w, block d t r f g w := by
  rw [GramJoin.bij hr]
  simp_rw [fixed]
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact congrArg ((MinorGraph.rate d.i r:ℂ) * ·) (Finset.sum_congr rfl
    fun w _ => worlds hr hf hg w)

end BPSW.GramBlock

#check @BPSW.GramBlock.fixed
#check @BPSW.GramBlock.worlds
#check @BPSW.GramBlock.identity
#print axioms BPSW.GramBlock.fixed
#print axioms BPSW.GramBlock.worlds
#print axioms BPSW.GramBlock.identity
