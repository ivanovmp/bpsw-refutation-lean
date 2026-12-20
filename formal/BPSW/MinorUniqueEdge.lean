import BPSW.MinorEdgeWeights
import BPSW.MinorUniqueEdgeGeometry

set_option Elab.async false

open scoped Classical

namespace BPSW.MinorUniqueEdge

open MinorCase (Data)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorMidpoint (Point Site res center space)
open MinorLabel (source target)
open MinorArray (total fill)
open MinorCompanion (tau)
open MinorLine (det)

variable {d : Data} {θ : Point} {e e' : Edge d}

private theorem source_tag (he : e ∈ links d θ) :
    e.1.1.2 ∈ PairTags.tags d.I d.P d.y := by
  have h := (MinorEdgeWeights.mem.mp he).1
  have hl := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  have hgood := (Finset.mem_product.mp hl).1
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hgood).1).2

/-- For a fixed source and selection of deleted entries, the filler and the
source insertion are unique. The product recovers the numerical tag. -/
theorem recover (he : e ∈ links d θ) (he' : e' ∈ links d θ)
    (h : source d.r e = source d.r e') (hD : e.1.2.1.1 = e'.1.2.1.1) :
    e.1.2.1 = e'.1.2.1 ∧ e.1.1.2 = e'.1.1.2 := by
  have hfill := congrArg Prod.fst h
  change fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2) =
    fill e'.1.2.1.1 e'.1.2.1.2 (d.r e'.1.1.2) at hfill
  rw [← hD] at hfill
  have hp : (e.1.2.1.2,d.r e.1.1.2) = (e'.1.2.1.2,d.r e'.1.1.2) :=
    (MinorArray.fill_bijective e.1.2.1.1).1 hfill
  have ht := congrArg TagChoice.product (congrArg Prod.snd hp)
  exact ⟨Prod.ext hD (congrArg Prod.fst hp),
    (d.sec _ (source_tag he)).symm.trans (ht.trans (d.sec _ (source_tag he')))⟩

private theorem short {x : Site d} (hx : x ∈ space d θ) :
    1 < center (res d) θ.2.1*tau x.2 (center (res d) θ.2.2) ∧
      center (res d) θ.2.1*tau x.2 (center (res d) θ.2.2) ≤ 2 := by
  have hp : MinorMidpoint.pass d θ x := (Finset.mem_filter.mp hx).2
  exact ⟨hp.1.2.2.1, hp.1.2.2.2.1⟩

private theorem primitive_of_space {x : Site d} (hx : x ∈ space d θ) :
    MinorFrame.primitive x.2 := by
  have hb : x ∈ MinorTemplate.base d.I d.P (MinorTarget.width d.b+1) (MinorCase.Z d) :=
    (Finset.mem_filter.mp hx).1
  exact (Finset.mem_filter.mp hb).2.2

theorem target_position (he : e ∈ links d θ) (he' : e' ∈ links d θ)
    (h : source d.r e = source d.r e') (hDraw : e.1.2.1 = e'.1.2.1)
    (ht : e.1.2.2 = e'.1.2.2) : e.2.2 = e'.2.2 := by
  obtain ⟨heM, hs, hx⟩ := MinorEdgeWeights.mem.mp he
  obtain ⟨heM', _, hy⟩ := MinorEdgeWeights.mem.mp he'
  have hsrc : e.2.1 = e'.2.1 := congrArg Prod.snd h
  have hdet : det e.2.1 e.2.2 = (total e.1.2.1.2:ℤ)*e.1.2.2 :=
    (Finset.mem_filter.mp heM).2.2.2
  have hdet' : det e'.2.1 e'.2.2 = (total e'.1.2.1.2:ℤ)*e'.1.2.2 :=
    (Finset.mem_filter.mp heM').2.2.2
  have hd : det e.2.1 e.2.2 = det e.2.1 e'.2.2 := by
    rw [hdet, hsrc, hdet', hDraw, ht]
  exact MinorUniqueEdgeGeometry.short_unique (primitive_of_space hs)
    (short hs).1 (short hx).1 (short hx).2 (short hy).1 (short hy).2 hd

theorem unique (he : e ∈ links d θ) (he' : e' ∈ links d θ)
    (h : source d.r e = source d.r e') (hD : e.1.2.1.1 = e'.1.2.1.1)
    (ha : e.1.1.1 = e'.1.1.1) (ht : e.1.2.2 = e'.1.2.2) : e = e' := by
  obtain ⟨hDraw, hc⟩ := recover he he' h hD
  exact Prod.ext (Prod.ext (Prod.ext ha hc) (Prod.ext hDraw ht))
    (Prod.ext (congrArg Prod.snd h) (target_position he he' h hDraw ht))

end BPSW.MinorUniqueEdge

#check @BPSW.MinorUniqueEdge.recover
#check @BPSW.MinorUniqueEdge.target_position
#check @BPSW.MinorUniqueEdge.unique
#print axioms BPSW.MinorUniqueEdge.recover
#print axioms BPSW.MinorUniqueEdge.target_position
#print axioms BPSW.MinorUniqueEdge.unique
