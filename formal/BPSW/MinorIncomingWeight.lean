import BPSW.MinorOneCode

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorIncomingWeight

open MinorCase (Data)
open MinorMidpoint (Point)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorTarget (width)
open MinorArray (total)
open TagChoice (Tags product)

theorem prob_one {I : Finset ℕ} {P : ℕ → Finset ℕ} (f : Tags I P) :
    MinorProb.prob (m:=1) (fun _ => f) = 1/(MinorProb.V I P*(product f:ℝ)) := by
  simp only [MinorProb.prob, pow_one, total, Fin.prod_univ_one]

theorem prob_one_product {I : Finset ℕ} {P : ℕ → Finset ℕ} (f : Tags I P) :
    (∏ j : ↥I, (1/((f j).val:ℝ))/MarkHarmonic.mass (P j.val)) =
      MinorProb.prob (m:=1) (fun _ => f) := by
  rw [prob_one, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
    ← Nat.cast_prod, Finset.prod_coe_sort I (fun j : ℕ => MarkHarmonic.mass (P j))]
  change (1/(product f:ℝ))/MinorProb.V I P = _
  rw [div_div, mul_comm (product f:ℝ)]

theorem rate_bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) :
    MinorGraph.rate d.i e.1.2.1 ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P := by
  have hlog : Nat.log 2 (total e.1.2.1.2) = d.i :=
    (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2.1
  have hΔ := (MinorPieces.size d.hf e.1.2.1.2).1
  have hnat : 2^d.i ≤ total e.1.2.1.2 := by
    rw [← hlog]
    exact Nat.pow_log_le_self _ hΔ.ne'
  have hreal : (↑(2^d.i:ℕ):ℝ)/(total e.1.2.1.2:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hΔ)).mpr
    simpa only [one_mul] using (show (↑(2^d.i:ℕ):ℝ) ≤ total e.1.2.1.2 by exact_mod_cast hnat)
  have hV : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  calc
    _ = (↑(2^d.i:ℕ):ℝ)/(total e.1.2.1.2:ℝ) *
        ((1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P) := by
      rw [MinorGraph.rate, d.hf.card, div_div, div_mul_div_comm, mul_one, mul_assoc]
    _ ≤ 1*((1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P) :=
      mul_le_mul_of_nonneg_right hreal (div_nonneg (by positivity) hV)
    _ = _ := one_mul _

theorem bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) :
    MinorGraph.rate d.i e.1.2.1 * MinorOneCode.prob (MinorEdgeSplit.incoming d e) ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)*MinorProb.prob (m:=1) (fun _ => d.r e.1.1.1) := by
  let f := d.r e.1.1.1
  let R : ℝ := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let V := MinorProb.V d.I d.P
  let p := MinorOneCode.prob (MinorEdgeSplit.incoming d e)
  have hp : 0 ≤ p := Finset.prod_nonneg fun _ _ => by positivity
  have hv : 0 ≤ V := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have hprob : p ≤ 1/(product f:ℝ) := MinorFreshSlotsCore.weight d.hf hg f
  change MinorGraph.rate d.i e.1.2.1 * p ≤ R*MinorProb.prob (m:=1) (fun _ => f)
  calc
    _ ≤ (R/V)*p := mul_le_mul_of_nonneg_right (rate_bound he) hp
    _ ≤ (R/V)*(1/(product f:ℝ)) := mul_le_mul_of_nonneg_left hprob
      (div_nonneg (by unfold R; positivity) hv)
    _ = _ := by
      rw [prob_one, div_mul_div_comm R V 1 (product f:ℝ),
        ← mul_div_assoc R 1 (V*(product f:ℝ))]

end BPSW.MinorIncomingWeight

#check @BPSW.MinorIncomingWeight.prob_one
#check @BPSW.MinorIncomingWeight.prob_one_product
#check @BPSW.MinorIncomingWeight.rate_bound
#check @BPSW.MinorIncomingWeight.bound
#print axioms BPSW.MinorIncomingWeight.prob_one
#print axioms BPSW.MinorIncomingWeight.prob_one_product
#print axioms BPSW.MinorIncomingWeight.rate_bound
#print axioms BPSW.MinorIncomingWeight.bound
