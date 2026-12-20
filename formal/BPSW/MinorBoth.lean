import BPSW.MinorGeometry
import BPSW.MinorPrimitive

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorBoth


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorGeometry
theorem first (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r (2^y) i (tags I P y) S T) (hw : wt D B e.2.1 ≠ 0) :
    left r e ∈ vertices I P (m+1) (2^i*2^y*L) L V := by
  obtain ⟨hem,hz,_,⟨hu,_,hu'⟩,_⟩ := Finset.mem_filter.mp he
  obtain ⟨hac,hp⟩ := Finset.mem_product.mp hem
  obtain ⟨hac',hcop⟩ := Finset.mem_filter.mp hac
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac'
  obtain ⟨hpa,_⟩ := Finset.mem_product.mp hp
  obtain ⟨hh,hg'⟩ := Finset.mem_product.mp hpa
  have hs := h.right (Finset.mem_product.mp hg').2
  have hl := h.left (Finset.mem_product.mp hh).1
  have hprod := MinorPieces.size hf e.2.2.2
  have hd := dyad hf he
  have hA := PairTags.bounds hf hg y _ ha
  have hC := PairTags.bounds hf hg y _ hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨hl,hs⟩⟩,(unique_fill _ _ _).mpr ⟨hu,hu'⟩,?_⟩
  rw [position hr he]
  refine ⟨MinorPrimitive.left h ((large h hb).trans_le hA.2.1) hA.2.2.1 hC.1 hC.2.2.1 hcop
      (z:=z e) (abs_le.mpr (Finset.mem_Icc.mp hz)) (p:=e.2.1)
      (Finset.mem_filter.mpr ⟨hpa,hw,rfl⟩) _ hprod.1
      (hprod.2.trans (Nat.pow_le_pow_right (by decide) hv)),?_,?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul hd.1 hC.2.1) (Finset.mem_Ioc.mp hl).1.le
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd.2.le hC.2.2.1.le) (Finset.mem_Ioc.mp hl).2).trans ?_
  calc
    _ = 8*(2^i*2^y*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem both (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r (2^y) i (tags I P y) S T) (hw : wt D B e.2.1 ≠ 0) :
    left r e ∈ vertices I P (m+1) (2^i*2^y*L) L V ∧
    right r e ∈ vertices I P (m+1) (2^i*2^y*L) L V := by
  refine ⟨first h hf hg hb hv hr he hw,first h hf hg hb hv hr (reverse_mem e he) ?_⟩
  simpa only [wt,rev,Prod.fst_swap,Prod.snd_swap,mul_comm] using hw

end BPSW.MinorBoth

#check @BPSW.MinorBoth.first
#check @BPSW.MinorBoth.both
#print axioms BPSW.MinorBoth.first
#print axioms BPSW.MinorBoth.both
