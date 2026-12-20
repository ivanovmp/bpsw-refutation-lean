import BPSW.MinorTagSplit
import BPSW.MinorUniqueEdge
import BPSW.MinorTag
import Mathlib.Data.Nat.GCD.BigOperators

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorMarkedProbe

open MinorCase (Data)
open MinorMidpoint (Point Site)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorLabel (source)
open MinorArray (Arr fill total)
open MinorMenu (high trial)
open MinorTrial (low lowerSet)
open TagChoice (Tags product)
open PairTags (tags)

variable {d : Data} {t : Point} {e e' : Edge d}

def probe (d : Data) (e : Edge d) (i : ↥d.I) : ℕ :=
  total e.1.2.1.2 * low i (d.r e.1.1.1)

private theorem edge_data (he : e ∈ links d t) :
    e.1.1.1 ∈ tags d.I d.P d.y ∧ e.1.1.2 ∈ tags d.I d.P d.y ∧
      e.1.1.1.Coprime e.1.1.2 ∧ MinorPad.accept (d.r e.1.1.1) (d.r e.1.1.2) e.1.2.1 := by
  obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1
  have hgood := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
  obtain ⟨hpair, hc⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
  exact ⟨ha, hb, hc, hshape.2.1⟩

theorem mem_trial (e : Edge d) (i : ↥d.I) :
    probe d e i ∈ trial (source d.r e).1 i := by
  refine Finset.mem_image.mpr ⟨(e.1.2.1.1, low i (d.r e.1.1.1)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · have hdrop : MinorMenu.drop (source d.r e).1 e.1.2.1.1 = e.1.2.1.2 := by
      funext j k
      exact MinorArray.fill_apply_succAbove _ _ _ k j
    change total (MinorMenu.drop (source d.r e).1 e.1.2.1.1) * low i (d.r e.1.1.1) = _
    rw [hdrop, probe]

theorem source_total (he : e ∈ links d t) :
    total (source d.r e).1 = total e.1.2.1.2 * e.1.1.2 := by
  change total (fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2)) = _
  rw [MinorArray.total_fill, d.sec _ (edge_data he).2.1]

private theorem coprime_filler {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hf : BandFamily.Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (f : Tags I P) (hn : ∀ i j, X j i ≠ f i) :
    (product f).Coprime (total X) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro j
  exact (MinorTag.coprime_iff hf hg f (X j)).mpr (fun i => (hn i j).symm)

theorem coprime_source (he : e ∈ links d t) :
    (product (d.r e.1.1.1)).Coprime (total (source d.r e).1) := by
  obtain ⟨ha, hc, hcop, hacc⟩ := edge_data he
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  rw [source_total he, Nat.coprime_mul_iff_right]
  exact ⟨coprime_filler d.hf hg _ _ hacc.2.1, by rwa [d.sec _ ha]⟩

theorem p_not_dvd (he : e ∈ links d t) (i : ↥d.I) :
    ¬ (d.r e.1.1.1 i).val ∣ total (source d.r e).1 := by
  intro h
  have hp := MinorTag.is_prime d.hf (d.r e.1.1.1) i
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, hp,
    Finset.dvd_prod_of_mem (fun j => (d.r e.1.1.1 j).val) (Finset.mem_univ i), h⟩)
    (coprime_source he)

theorem gcd_probe (he : e ∈ links d t) (i : ↥d.I) :
    (probe d e i).gcd (total (source d.r e).1) = total e.1.2.1.2 := by
  have hlow : low i (d.r e.1.1.1) ∣ product (d.r e.1.1.1) :=
    Finset.prod_dvd_prod_of_subset _ _ (fun j => (d.r e.1.1.1 j).val) (Finset.filter_subset _ _)
  have hc : (low i (d.r e.1.1.1)).Coprime e.1.1.2 := by
    have h := (edge_data he)
    have hc' : (product (d.r e.1.1.1)).Coprime e.1.1.2 := by
      rw [d.sec _ h.1]
      exact h.2.2.1
    exact hc'.coprime_dvd_left hlow
  rw [probe, source_total he, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

theorem same_filler_total (he : e ∈ links d t) (he' : e' ∈ links d t)
    {i : ↥d.I} (hs : source d.r e = source d.r e') (hp : probe d e i = probe d e' i) :
    total e.1.2.1.2 = total e'.1.2.1.2 := by
  rw [← gcd_probe he i, ← gcd_probe he' i, hp, hs]

/-- Equality of the filler totals determines all removed slots at a common source. -/
theorem same_pick (he : e ∈ links d t) (he' : e' ∈ links d t)
    {i : ↥d.I} (hs : source d.r e = source d.r e')
    (hp : probe d e i = probe d e' i) :
    e.1.2.1.1 = e'.1.2.1.1 := by
  have ht := same_filler_total he he' hs hp
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have hc := coprime_filler d.hf hg e.1.2.1.2 (d.r e.1.1.2) (edge_data he).2.2.2.2.2
  funext k
  by_contra hne
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
  have hslot : d.r e.1.1.2 k = e'.1.2.1.2 j k := by
    have h := congrArg (fun x : Site d => x.1 (e.1.2.1.1 k) k) hs
    change fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2) (e.1.2.1.1 k) k =
      fill e'.1.2.1.1 e'.1.2.1.2 (d.r e'.1.1.2) (e.1.2.1.1 k) k at h
    rwa [MinorArray.fill_apply_same, ← hj, MinorArray.fill_apply_succAbove] at h
  have hd : (d.r e.1.1.2 k).val ∣ total e.1.2.1.2 := by
    rw [ht, hslot]
    exact (Finset.dvd_prod_of_mem (fun l => (e'.1.2.1.2 j l).val) (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun x => product (e'.1.2.1.2 x)) (Finset.mem_univ j))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, MinorTag.is_prime d.hf (d.r e.1.1.2) k,
    Finset.dvd_prod_of_mem (fun l => (d.r e.1.1.2 l).val) (Finset.mem_univ k), hd⟩) hc

theorem same_tag (he : e ∈ links d t) (he' : e' ∈ links d t) {i : ↥d.I}
    (hs : source d.r e = source d.r e') (hprobe : probe d e i = probe d e' i)
    (hp : (d.r e.1.1.1 i).val = (d.r e'.1.1.1 i).val)
    (hhigh : ∀ j : ↥d.I, i < j → d.r e.1.1.1 j = d.r e'.1.1.1 j) :
    e.1.1.1 = e'.1.1.1 := by
  have ht := same_filler_total he he' hs hprobe
  have hlow : low i (d.r e.1.1.1) = low i (d.r e'.1.1.1) := by
    apply Nat.eq_of_mul_eq_mul_left (MinorPieces.size d.hf e.1.2.1.2).1
    unfold probe at hprobe
    rwa [← ht] at hprobe
  rw [← d.sec _ (edge_data he).1, ← d.sec _ (edge_data he').1,
    MinorTagSplit.product_split _ i, MinorTagSplit.product_split _ i,
    hp, hlow, MinorTagSplit.high_eq i _ _ hhigh]

theorem det_eq (he : e ∈ links d t) (i : ↥d.I)
    (ht : e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1) :
    MinorLine.det e.2.1 e.2.2 = (total (source d.r e).1:ℤ) -
      ((d.r e.1.1.1 i).val:ℤ) * high i (d.r e.1.1.1) * probe d e i := by
  have hd := (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2.2.2
  have hf : (total (source d.r e).1:ℤ) = (total e.1.2.1.2:ℤ) * e.1.1.2 := by
    exact_mod_cast source_total he
  have ha : (e.1.1.1:ℤ) =
      ((d.r e.1.1.1 i).val:ℤ) * high i (d.r e.1.1.1) * low i (d.r e.1.1.1) := by
    exact_mod_cast (d.sec _ (edge_data he).1).symm.trans (MinorTagSplit.product_split _ i)
  rw [hd, ht, hf, probe, Nat.cast_mul, ha]
  ring

theorem sharp_injective (he : e ∈ links d t) (he' : e' ∈ links d t) {i : ↥d.I}
    (hs : source d.r e = source d.r e') (hprobe : probe d e i = probe d e' i)
    (hp : (d.r e.1.1.1 i).val = (d.r e'.1.1.1 i).val)
    (hhigh : ∀ j : ↥d.I, i < j → d.r e.1.1.1 j = d.r e'.1.1.1 j)
    (ht : e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1)
    (ht' : e'.1.2.2 = (e'.1.1.2:ℤ) - e'.1.1.1) : e = e' := by
  have hq := same_pick he he' hs hprobe
  have ha := same_tag he he' hs hprobe hp hhigh
  have hc := (MinorUniqueEdge.recover he he' hs hq).2
  exact MinorUniqueEdge.unique he he' hs hq ha (by rw [ht, ht', ha, hc])

end BPSW.MinorMarkedProbe

#check @BPSW.MinorMarkedProbe.probe
#print axioms BPSW.MinorMarkedProbe.probe
#check @BPSW.MinorMarkedProbe.mem_trial
#print axioms BPSW.MinorMarkedProbe.mem_trial
#check @BPSW.MinorMarkedProbe.source_total
#print axioms BPSW.MinorMarkedProbe.source_total
#check @BPSW.MinorMarkedProbe.coprime_source
#print axioms BPSW.MinorMarkedProbe.coprime_source
#check @BPSW.MinorMarkedProbe.p_not_dvd
#print axioms BPSW.MinorMarkedProbe.p_not_dvd
#check @BPSW.MinorMarkedProbe.gcd_probe
#print axioms BPSW.MinorMarkedProbe.gcd_probe
#check @BPSW.MinorMarkedProbe.same_filler_total
#print axioms BPSW.MinorMarkedProbe.same_filler_total
#check @BPSW.MinorMarkedProbe.same_pick
#print axioms BPSW.MinorMarkedProbe.same_pick
#check @BPSW.MinorMarkedProbe.same_tag
#print axioms BPSW.MinorMarkedProbe.same_tag
#check @BPSW.MinorMarkedProbe.det_eq
#print axioms BPSW.MinorMarkedProbe.det_eq
#check @BPSW.MinorMarkedProbe.sharp_injective
#print axioms BPSW.MinorMarkedProbe.sharp_injective
