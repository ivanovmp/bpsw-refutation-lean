import BPSW.MinorIncomingWeight

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorHigherWeight

open MinorCase (Data)
open MinorMidpoint (Point)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorTarget (width)
open MinorOneCode (higher primeAt prob)

theorem primeAt_injective (d : Data) (e : Edge d) : Function.Injective (primeAt d e) := by
  intro i j he
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hn) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val from he.symm ▸ (d.r e.1.1.1 j).property)

theorem prob_higher (d : Data) (e : Edge d) (i : ↥d.I) :
    prob (higher d e i) =
      ∏ j ∈ (Finset.univ : Finset ↥d.I).filter (fun j => i < j), 1/((primeAt d e j:ℝ)+1) := by
  rw [prob, higher, Finset.prod_image (primeAt_injective d e).injOn]

theorem bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) (i : ↥d.I) :
    MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)*
        ∏ j ∈ (Finset.univ : Finset ↥d.I).filter (fun j => i < j),
          (1/((d.r e.1.1.1 j).val:ℝ))/MarkHarmonic.mass (d.P j.val) := by
  let R : ℝ := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let V := MinorProb.V d.I d.P
  let T := (Finset.univ : Finset ↥d.I).filter (fun j => i < j)
  let a (j : ↥d.I) : ℝ := 1/(primeAt d e j:ℝ)
  let v (j : ↥d.I) : ℝ := MarkHarmonic.mass (d.P j.val)
  have ha (j : ↥d.I) : 0 ≤ a j := by dsimp only [a]; positivity
  have hv (j : ↥d.I) : 1 ≤ v j := (d.hf.size j.val j.property).1
  have hV : 0 ≤ V := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hVprod : (∏ j ∈ T, v j) ≤ V := by
    dsimp only [V, MinorProb.V]
    rw [← Finset.prod_coe_sort d.I (fun j : ℕ => MarkHarmonic.mass (d.P j))]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ T)
      (fun j _ => zero_le_one.trans (hv j)) (fun j _ _ => hv j)
  have hR : 0 ≤ R := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have hp : 0 ≤ prob (higher d e i) := Finset.prod_nonneg fun _ _ => by positivity
  have hprob : prob (higher d e i) ≤ ∏ j ∈ T, a j := by
    rw [prob_higher]
    apply Finset.prod_le_prod
    · intro j _
      positivity
    · intro j _
      exact one_div_le_one_div_of_le (by exact_mod_cast (MinorTag.is_prime d.hf (d.r e.1.1.1) j).pos)
        (le_add_of_nonneg_right zero_le_one)
  change MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) ≤ R*(∏ j ∈ T, a j/v j)
  calc
    _ ≤ (R/V)*prob (higher d e i) :=
      mul_le_mul_of_nonneg_right (MinorIncomingWeight.rate_bound he) hp
    _ = R*(prob (higher d e i)/V) := by rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ R*((∏ j ∈ T, a j)/V) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprob hV) hR
    _ ≤ R*((∏ j ∈ T, a j)/(∏ j ∈ T, v j)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ?_ ?_ hVprod) hR
      · exact Finset.prod_nonneg fun j _ => ha j
      · exact Finset.prod_pos fun j _ => zero_lt_one.trans_le (hv j)
    _ = _ := congrArg (R * ·) (Finset.prod_div_distrib (s:=T) a v).symm

end BPSW.MinorHigherWeight

#check @BPSW.MinorHigherWeight.primeAt_injective
#check @BPSW.MinorHigherWeight.prob_higher
#check @BPSW.MinorHigherWeight.bound
#print axioms BPSW.MinorHigherWeight.primeAt_injective
#print axioms BPSW.MinorHigherWeight.prob_higher
#print axioms BPSW.MinorHigherWeight.bound
