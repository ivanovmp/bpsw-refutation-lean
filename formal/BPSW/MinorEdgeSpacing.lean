import BPSW.MinorPlain
import BPSW.MinorDirection
import BPSW.MinorSeparated

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorEdgeSpacing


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

noncomputable def scaleY (d : Data) (t : Point) := center (res d) t.2.1
noncomputable def angle (d : Data) (t : Point) := center (res d) t.2.2
noncomputable def height (d : Data) (t : Point) := L (scaleY d t) (angle d t)
noncomputable def dir (d : Data) (t : Point) (e : Edge d) :=
  (e.1.2.2:ℝ)/height d t e.2.2

variable {d : Data} {t : Point} {e e' : Edge d} {x : Site d} {i : ↥d.I}
    {p : ℕ} {w : Choice d}

theorem short (hx : x ∈ space d t) : 1 < height d t x.2 ∧ height d t x.2 ≤ 2 := by
  have h : pass d t x := (Finset.mem_filter.mp hx).2
  exact ⟨h.1.2.2.1,h.1.2.2.2.1⟩

theorem prim (hx : x ∈ space d t) : primitive x.2 := by
  have h : x ∈ MinorTemplate.base d.I d.P (width d.b+1) (Z d) := (Finset.mem_filter.mp hx).1
  exact (Finset.mem_filter.mp h).2.2

theorem new_prime (he : e ∈ links d t) (hp : primeAt d e i = p) :
    p.Prime ∧ d.b^900 < p ∧ p < 2*2^d.y := by
  subst p
  have h := (mem.mp he).1
  have hg := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).1
  have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
  have hl := PairTags.bounds d.hf d.hg _ _ ha
  have hdiv : primeAt d e i ∣ e.1.1.1 :=
    by
      rw [← d.sec _ ha] -- use the product in the divisibility target
      exact Finset.dvd_prod_of_mem (fun j : ↥d.I => (d.r e.1.1.1 j).val) (Finset.mem_univ i)
  have hh := d.prime _ i.property _ (d.r e.1.1.1 i).property
  exact ⟨hh.1,hh.2,(Nat.le_of_dvd hl.1 hdiv).trans_lt hl.2.2.1⟩

theorem no_dvd (he : e ∈ links d t) (hp : primeAt d e i = p) :
    ¬p ∣ MinorArray.total (source d.r e).1 := by
  have hn := (Finset.mem_sdiff.mp (in_rest he i)).2
  rw [hp] at hn
  have h := (mem.mp he).2.1
  have hx : source d.r e ∈ MinorTemplate.base d.I d.P (width d.b+1) (Z d) :=
    (Finset.mem_filter.mp h).1
  have hu := (Finset.mem_filter.mp hx).2.1
  rw [← MinorInitialSupport.prod d.hf (le_trans (by decide) d.hg) _ hu]
  intro hd
  obtain ⟨q,hq,hpq⟩ := ((new_prime he hp).1.prime.dvd_finsetProd_iff (fun q => q)).mp hd
  have hq' : q.Prime := by
    obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp hq
    exact MinorTag.is_prime d.hf _ k
  exact hn (((Nat.dvd_prime hq').mp hpq).resolve_left (new_prime he hp).1.ne_one ▸ hq)

theorem code_eq (he : e ∈ links d t) (hp : primeAt d e i = p) (hs : showAt d e i w)
    {j : ↥d.I} (hp' : primeAt d e' j = p) (hs' : showAt d e' j w) :
    code p e.2.2 = code p e'.2.2 := by
  have hh := (Finset.mem_sdiff.mp (in_rest he i)).1
  rw [hp] at hh
  exact (hs ⟨p,hh⟩ hp.symm).symm.trans (hs' ⟨p,hh⟩ hp'.symm)

theorem label (he : e ∈ links d t) :
    det e.2.1 e.2.2 = (MinorArray.total e.1.2.1.2:ℤ)*e.1.2.2 :=
  (Finset.mem_filter.mp (mem.mp he).1).2.2.2

theorem space_bound (he : e ∈ links d t) (he' : e' ∈ links d t)
    (hp : primeAt d e i = p) (hs : showAt d e i w)
    {j : ↥d.I} (hp' : primeAt d e' j = p) (hs' : showAt d e' j w)
    (hx : source d.r e = source d.r e') (hq : e.1.2.1.1 = e'.1.2.1.1)
    (ha : e.1.1.1 = e'.1.1.1) (hne : e ≠ e') :
    (p:ℝ) ≤ 4*|dir d t e - dir d t e'| := by
  obtain ⟨hD,_⟩ := recover he he' hx hq
  have hz : e.2.1 = e'.2.1 := congrArg Prod.snd hx
  have hv := (mem.mp he).2.2
  have hw := (mem.mp he').2.2
  have hpp := (new_prime he hp).1
  have hnd : ¬p ∣ MinorArray.total e.1.2.1.2 := by
    intro h
    apply no_dvd he hp
    rw [source,MinorArray.total_fill]
    exact dvd_mul_of_dvd_left h _
  have hd : (p:ℤ) ∣ det e.2.2 e'.2.2 :=
    (MinorProjective.eq_iff hpp (prim hv) (prim hw)).mp (code_eq he hp hs hp' hs')
  have hl : det e.2.1 e'.2.2 = (MinorArray.total e.1.2.1.2:ℤ)*e'.1.2.2 := by
    rw [hz,hD,label he']
  obtain ⟨h1,h2⟩ := short hv
  obtain ⟨h3,h4⟩ := short hw
  have hn : det e.2.2 e'.2.2 ≠ 0 := by
    intro h
    have hsame : e.2.2 = e'.2.2 := MinorUniqueEdgeGeometry.short_unique
      (prim hv) h1 h1 h2 h3 h4 (by change det e.2.2 e.2.2 = det e.2.2 e'.2.2; rw [h]; unfold det; ring)
    have heq : e.1.2.2 = e'.1.2.2 := by
      apply mul_left_cancel₀ (show (MinorArray.total e.1.2.1.2:ℤ) ≠ 0 from
        Nat.cast_ne_zero.mpr (fun h0 => hnd (by rw [h0]; exact dvd_zero _)))
      rw [← label he,← hl,hsame]
    exact hne (MinorUniqueEdge.unique he he' hx hq ha heq)
  exact separation (prim (mem.mp he).2.1) (label he) hl hpp hnd hd hn
    (short (mem.mp he).2.1).1 h1 h3 h2 h4

end BPSW.MinorEdgeSpacing

#check @BPSW.MinorEdgeSpacing.short
#check @BPSW.MinorEdgeSpacing.prim
#check @BPSW.MinorEdgeSpacing.new_prime
#check @BPSW.MinorEdgeSpacing.no_dvd
#check @BPSW.MinorEdgeSpacing.code_eq
#check @BPSW.MinorEdgeSpacing.label
#check @BPSW.MinorEdgeSpacing.space_bound
#print axioms BPSW.MinorEdgeSpacing.short
#print axioms BPSW.MinorEdgeSpacing.prim
#print axioms BPSW.MinorEdgeSpacing.new_prime
#print axioms BPSW.MinorEdgeSpacing.no_dvd
#print axioms BPSW.MinorEdgeSpacing.code_eq
#print axioms BPSW.MinorEdgeSpacing.label
#print axioms BPSW.MinorEdgeSpacing.space_bound
