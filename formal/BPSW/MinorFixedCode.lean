import BPSW.MinorEdgeSpacing

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFixedCode


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

noncomputable def hits (d : Data) (t : Point) (x : Site d) (i : ↥d.I) (p : ℕ)
    (w : Choice d) :=
  (links d t).filter fun e => source d.r e = x ∧ primeAt d e i = p ∧ showAt d e i w

variable {d : Data} {t : Point} {e e' : Edge d} {x : Site d} {i : ↥d.I}
    {p : ℕ} {w : Choice d}

theorem mem : e ∈ hits d t x i p w ↔
    e ∈ links d t ∧ source d.r e = x ∧ primeAt d e i = p ∧ showAt d e i w := Finset.mem_filter

theorem same_index {j : ↥d.I} (h : primeAt d e i = primeAt d e' j) : i = j := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hn) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val from h.symm ▸ (d.r e'.1.1.1 j).property)

theorem separate (h : e ∈ hits d t x i p w) (h' : e' ∈ hits d t x i p w)
    (hq : e.1.2.1.1 = e'.1.2.1.1) (ha : e.1.1.1 = e'.1.1.1) (hne : e ≠ e') :
    (p:ℝ) ≤ 4*|dir d t e - dir d t e'| := by
  obtain ⟨he,hx,hp,hs⟩ := mem.mp h
  obtain ⟨he',hx',hp',hs'⟩ := mem.mp h'
  exact space_bound he he' hp hs hp' hs' (hx.trans hx'.symm) hq ha hne

theorem card (hp : 0 < p) (E : Finset (Edge d)) (hE : E ⊆ hits d t x i p w)
    (q : MinorArray.Pick d.I (width d.b+1)) (a : ℕ)
    (hf : ∀ e ∈ E, e.1.2.1.1 = q ∧ e.1.1.1 = a) :
    (E.card:ℝ) ≤ 8*(↑(2^d.y:ℕ):ℝ)/p+1 := by
  refine MinorSeparated.bound E (dir d t) _ _ (by positivity) (by positivity) ?_ ?_
  · intro e he
    have hl := (mem.mp (hE he)).1
    have hm := (MinorEdgeWeights.mem.mp hl).1
    have ht := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
    have hw := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    have h : |e.1.2.2| ≤ (↑(2^d.y:ℕ):ℤ) := abs_le.mpr (Finset.mem_Icc.mp hw)
    have hh : 1 < height d t e.2.2 := (short (MinorEdgeWeights.mem.mp hl).2.2).1
    rw [dir,abs_div,abs_of_pos (zero_lt_one.trans hh)]
    exact (div_le_self (abs_nonneg _) hh.le).trans (by exact_mod_cast h)
  · intro e he e' he' hn
    exact separate (hE he) (hE he') ((hf _ he).1.trans (hf _ he').1.symm)
      ((hf _ he).2.trans (hf _ he').2.symm) hn

end BPSW.MinorFixedCode

#check @BPSW.MinorFixedCode.mem
#check @BPSW.MinorFixedCode.same_index
#check @BPSW.MinorFixedCode.separate
#check @BPSW.MinorFixedCode.card
#print axioms BPSW.MinorFixedCode.mem
#print axioms BPSW.MinorFixedCode.same_index
#print axioms BPSW.MinorFixedCode.separate
#print axioms BPSW.MinorFixedCode.card
