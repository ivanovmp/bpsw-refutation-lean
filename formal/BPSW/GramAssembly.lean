import BPSW.GramBlock
import BPSW.GramBudget

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramAssembly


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

open GramBlock (term block)
open GramBudget (draws mass mass_nonneg rate_nonneg)
open MinorOrbit (size)

noncomputable def price (d : Data) := 4^8000*GramPhysical.rate d

theorem price_nonneg (d : Data) : 0 ≤ price d :=
  mul_nonneg (pow_nonneg (by norm_num) _) (by unfold GramPhysical.rate; positivity)

noncomputable def cost (d : Data) (t : Point) (r : Draw d) (f : Family d) (w : Choice d) :=
  ∑ x ∈ seen d t r w, ‖value d r f x w‖^2

theorem cost_nonneg (d : Data) (t : Point) (r : Draw d) (f : Family d) (w : Choice d) :
    0 ≤ cost d t r f w := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_le (d : Data) (t : Point) (r : Draw d) (f : Family d) :
    (∑ w, cost d t r f w) ≤ mass d t r f := by
  unfold cost mass sqNorm
  rw [Finset.sum_comm (s:=ends d t r)]
  exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem sum_worlds (ht : t ∈ grid (res d)) (hr : Allowed d r) (f g : Family d) :
    ‖∑ w, block d t r f g w‖^2 ≤ price d * mass d t r f * mass d t r g := by
  refine (GramCauchy.sum Finset.univ _ (cost d t r f) (cost d t r g) (price_nonneg d)
    (fun w _ => cost_nonneg _ _ _ _ w) (fun w _ => cost_nonneg _ _ _ _ w)
    (fun w _ => GramCoprime.bound ht hr w (fun x => value d r f x w)
      (fun x => value d r g x w))).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cost_le _ _ _ _) (price_nonneg _))
    (cost_le _ _ _ _) (Finset.sum_nonneg fun _ _ => cost_nonneg _ _ _ _ _)
    (mul_nonneg (price_nonneg _) (mass_nonneg _ _ _ _))

theorem clean_identity (hf : Good d t f) (hg : Good d t g) :
    clean d t f g = ∑ r ∈ draws d, (MinorGraph.rate d.i r:ℂ) * ∑ w, block d t r f g w := by
  have hm : Set.MapsTo (fun e : Edge d => e.1.2.1) (links d t) (draws d) :=
    fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,GramJoin.allowed he⟩
  change (∑ e ∈ links d t, term d t f g e) = _
  rw [← Finset.sum_fiberwise_of_maps_to hm (term d t f g)]
  exact Finset.sum_congr rfl fun _ hr => GramBlock.identity (Finset.mem_filter.mp hr).2 hf hg

theorem clean_bound (ht : t ∈ grid (res d)) (hf : Good d t f) (hg : Good d t g) :
    ‖clean d t f g‖^2 ≤ price d *
      ((1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) f) *
      ((1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) g) := by
  have nn (p : Family d) :
      0 ≤ ∑ r ∈ draws d, MinorGraph.rate d.i r * mass d t r p :=
    Finset.sum_nonneg fun r _ => mul_nonneg (rate_nonneg d r) (mass_nonneg d t r p)
  rw [clean_identity hf hg]
  refine (GramCauchy.weighted (draws d) (MinorGraph.rate d.i)
    (fun r => ∑ w, block d t r f g w) (fun r => mass d t r f) (fun r => mass d t r g)
    (price_nonneg d) (fun r _ => rate_nonneg d r)
    (fun r _ => mass_nonneg _ _ _ _) (fun r _ => mass_nonneg _ _ _ _)
    (fun _ hr => sum_worlds ht (Finset.mem_filter.mp hr).2 f g)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (GramBudget.bound hf) (price_nonneg d))
    (GramBudget.bound hg) (nn g) (mul_nonneg (price_nonneg d) ((nn f).trans (GramBudget.bound hf)))

end BPSW.GramAssembly

#check @BPSW.GramAssembly.price_nonneg
#check @BPSW.GramAssembly.cost_nonneg
#check @BPSW.GramAssembly.cost_le
#check @BPSW.GramAssembly.sum_worlds
#check @BPSW.GramAssembly.clean_identity
#check @BPSW.GramAssembly.clean_bound
#print axioms BPSW.GramAssembly.price_nonneg
#print axioms BPSW.GramAssembly.cost_nonneg
#print axioms BPSW.GramAssembly.cost_le
#print axioms BPSW.GramAssembly.sum_worlds
#print axioms BPSW.GramAssembly.clean_identity
#print axioms BPSW.GramAssembly.clean_bound
