import BPSW.MinorNormal

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDecode


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal
private theorem loc (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Place I P m} (hx : x ∈ places I P m U L V Z g) :
    MinorFrame.act g x.2 = (((pos (decode g x)).1:ℤ),((pos (decode g x)).2:ℤ)) := by
  have he := congrArg Prod.snd (encode_decode hU hV hg hx)
  exact (congrArg (MinorFrame.act g) he.symm).trans (MinorFrame.act_back hU hV hg _)

theorem finish_decode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Place I P m} (hx : x ∈ places I P m U L V Z g)
    (he : finish x) : endAt pos g (decode g x) := by
  have hl := loc hU hV hg hx
  unfold finish at he
  rw [he] at hl
  simp only [MinorFrame.act,dot,mul_one,mul_zero,add_zero,Prod.mk.injEq,Int.ofNat_inj] at hl
  exact Prod.ext hl.1.symm hl.2.symm

theorem recover (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    {a : Arrow I P m} (ha : a ∈ arrows r A Y i (clip Z))
    (hl : source r a ∈ places I P (m+1) U L V Z g)
    (ht : target r a ∈ places I P (m+1) U L V Z g) :
    z (backward r g a) = a.1.2.2 ∧ forward r g (backward r g a) = a := by
  have hh := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1).1
  obtain ⟨hac,_⟩ := Finset.mem_filter.mp hh
  obtain ⟨hac₁,hac₂⟩ := Finset.mem_product.mp hac
  have hz : z (backward r g a) = a.1.2.2 := by
    apply mul_left_cancel₀ (by exact_mod_cast (MinorPieces.size hf a.1.2.1.2).1.ne' :
      (total a.1.2.1.2:ℤ) ≠ 0)
    have hd := (Finset.mem_filter.mp ha).2.2.2
    rw [← hd]
    change _ = MinorLine.det (source r a).2 (target r a).2
    rw [← MinorFrame.det_act hU hV hg,loc hU hV hg hl,loc hU hV hg ht]
    simp only [backward,z,MinorCount.det,ArcGate.t,pairOf,MinorLine.det,pos,decode,source,
      target,total_fill,hr _ hac₁,hr _ hac₂,Nat.cast_mul]
    ring
  refine ⟨hz,Prod.ext ?_ ?_⟩
  · exact Prod.ext rfl (Prod.ext rfl hz)
  have hl' := congrArg Prod.snd (encode_decode hU hV hg hl)
  have ht' := congrArg Prod.snd (encode_decode hU hV hg ht)
  exact Prod.ext hl' ht'

end BPSW.MinorDecode

#check @BPSW.MinorDecode.recover
#check @BPSW.MinorDecode.finish_decode
#print axioms BPSW.MinorDecode.recover
#print axioms BPSW.MinorDecode.finish_decode
