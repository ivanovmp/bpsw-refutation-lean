import BPSW.MinorLabel
import BPSW.MinorGeometry
import BPSW.MinorWalkNear
import BPSW.MinorPinned

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDatum


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

open BPSW.MinorLabel BPSW.MinorGeometry BPSW.MinorWord BPSW.MinorPinned

theorem use_iff {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {e : β} :
    e ∈ usable E R s t ↔ e ∈ R ∧ s e ∈ E ∧ t e ∈ E := Finset.mem_filter

theorem forward_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) {C : Finset Vec}
    (hl : point g (left r e) ∈ C) (ht : point g (right r e) ∈ C) :
    forward r g e ∈ arrows r A Y i C := by
  obtain ⟨hm,hz,hi,ha,_⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hm).1,Finset.mem_product.mpr ⟨Finset.mem_univ _,hz⟩⟩,
      Finset.mem_product.mpr ⟨hl,ht⟩⟩,hi,ha,?_⟩
  change MinorLine.det (point g (left r e)) (point g (right r e)) = (total e.2.2.2:ℤ)*z e
  rw [← MinorFrame.det_act hU hV hg,point,point,MinorFrame.act_back hU hV hg,
    MinorFrame.act_back hU hV hg]
  exact determinant hr he

theorem bound (hf : Family J b I P) (hV : 0 < V) (hr : ∀ a ∈ A, product (r a) = a)
    (p : Word (Edge I P m) n)
    (hp : p ∈ paths (vertices I P (m+1) U L V) (edges F r Y i A S T) (left r) (right r) n)
    (hg : endAt pos g (stop (right r) p)) (l : Fin (n+1)) :
    (MinorNear.det (g.1,g.2.1) (pos (left r (p l)))).natAbs ≤ 8*(n+1)*(2^i*Y) ∧
    (MinorNear.det (g.1,g.2.1) (pos (right r (p l)))).natAbs ≤ 8*(n+1)*(2^i*Y) := by
  unfold endAt at hg
  rw [← hg]
  refine MinorWalkNear.bound (P:=pos) (H:=2^i*Y) hV (fun x hx => Finset.mem_Ioc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2) ?_ p hp l
  intro e he
  have hm := (use_iff.mp he).1
  rw [determinant hr hm,Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc]
  have hz : |z e| ≤ (Y:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).2.1)
  rw [← Int.natCast_natAbs] at hz
  exact Nat.mul_le_mul (dyad hf hm).2.le (by exact_mod_cast hz)

end BPSW.MinorDatum

#check @BPSW.MinorDatum.use_iff
#check @BPSW.MinorDatum.forward_mem
#check @BPSW.MinorDatum.bound
#print axioms BPSW.MinorDatum.use_iff
#print axioms BPSW.MinorDatum.forward_mem
#print axioms BPSW.MinorDatum.bound
