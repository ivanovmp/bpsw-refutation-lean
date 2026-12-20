import BPSW.MinorDecode

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 400000
open scoped BigOperators Classical


namespace BPSW.MinorBackward


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorDatum BPSW.MinorTarget BPSW.MinorRecode BPSW.MinorDecode

theorem maps (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y Z n : ℕ) :
    Maps (nodes J b y L V Z U g I P (width b))
      (arrows r A Y i (clip Z)) (source r) (target r) finish
      (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g) n (decode g) (backward r g) := by
  constructor
  · intro p hp _ l
    obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
    have hl' := (Finset.mem_filter.mp hl).1
    have ht' := (Finset.mem_filter.mp ht).1
    have h1 := decode_mem hU hV hg hf hl'
    have h2 := decode_mem hU hV hg hf ht'
    have hz := (recover hU hV hg hf hr he hl' ht').1
    obtain ⟨h0,hi,ha,_⟩ := Finset.mem_filter.mp he
    obtain ⟨hac,hs⟩ := Finset.mem_product.mp (Finset.mem_product.mp h0).1
    obtain ⟨hL,hS⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    obtain ⟨hR,hN⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    refine ⟨use_iff.mpr ⟨?_,h1,h2⟩,rfl,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hac,Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL,hN⟩,Finset.mem_product.mpr ⟨hR,hS⟩⟩,
      Finset.mem_univ _⟩⟩,?_,hi,ha,?_⟩
    · rw [hz]
      exact (Finset.mem_product.mp hs).2
    exact (test_iff (MinorFixed.tests J b y) r (backward r g (p l))).mpr
      ⟨decode_ok (a:=source r (p l)) hU hV hg hl,decode_ok (a:=target r (p l)) hU hV hg ht⟩
  intro x hx hh
  exact finish_decode hU hV hg (Finset.mem_filter.mp hx).1 hh

theorem undo (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y Z n : ℕ) :
    Each (nodes J b y L V Z U g I P (width b)) (arrows r A Y i (clip Z))
      (source r) (target r) finish n (fun a => forward r g (backward r g a) = a) := by
  intro p hp _ l
  obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
  exact (recover hU hV hg hf hr he (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp ht).1).2

end BPSW.MinorBackward

#check @BPSW.MinorBackward.maps
#check @BPSW.MinorBackward.undo
#print axioms BPSW.MinorBackward.maps
#print axioms BPSW.MinorBackward.undo
