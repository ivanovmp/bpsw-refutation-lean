import BPSW.MinorLabel
import BPSW.MinorWord

set_option Elab.async false

open scoped Classical

namespace BPSW.MinorArrowReverse

open MinorLabel (Arrow source target shape arrows)
open MinorLine (Vec det)
open MinorArray (Arr total)
open TagChoice (Tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m Y i : ℕ}
variable {r : ℕ → Tags I P} {A : Finset ℕ} {C : Finset Vec} {e : Arrow I P m}

/-- Reverse the endpoints, preserving the draw and negating the
determinant label. -/
def rev (e : Arrow I P m) : Arrow I P m :=
  (((e.1.1.2,e.1.1.1),e.1.2.1,-e.1.2.2),e.2.2,e.2.1)

@[simp] theorem rev_rev (e : Arrow I P m) : rev (rev e) = e := by
  rcases e with ⟨⟨⟨a,c⟩,D,t⟩,x,y⟩
  simp [rev]

@[simp] theorem source_rev (r : ℕ → Tags I P) (e : Arrow I P m) :
    source r (rev e) = target r e := rfl

@[simp] theorem target_rev (r : ℕ → Tags I P) (e : Arrow I P m) :
    target r (rev e) = source r e := rfl

private theorem arrow_mem (h : e ∈ arrows r A Y i C) :
    rev e ∈ arrows r A Y i C := by
  obtain ⟨hp, hshape⟩ := Finset.mem_filter.mp h
  obtain ⟨hlabel, hxy⟩ := Finset.mem_product.mp hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hgood, hdt⟩ := Finset.mem_product.mp hlabel
  obtain ⟨_, hwindow⟩ := Finset.mem_product.mp hdt
  obtain ⟨hpair, hcop⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hpair
  have hgood' : (e.1.1.2,e.1.1.1) ∈ PairOverlap.good A :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, hcop.symm⟩
  have hwindow' : -e.1.2.2 ∈ MinorKernel.window Y := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hwindow
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨hlog, hacc, hdet⟩ := hshape
  obtain ⟨hu, hnew₁, hnew₂⟩ := hacc
  have hdet' : det e.2.2 e.2.1 = (total e.1.2.1.2:ℤ)*(-e.1.2.2) := by
    unfold det at hdet ⊢
    linear_combination -hdet
  have hshape' : shape r i (rev e) := ⟨hlog, ⟨hu, hnew₂, hnew₁⟩, hdet'⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hgood', Finset.mem_product.mpr ⟨Finset.mem_univ _, hwindow'⟩⟩,
      Finset.mem_product.mpr ⟨hy, hx⟩⟩, hshape'⟩

theorem mem_arrows : rev e ∈ arrows r A Y i C ↔ e ∈ arrows r A Y i C :=
  ⟨fun h => by simpa only [rev_rev] using arrow_mem h, arrow_mem⟩

theorem use_rev (X : Finset (Arr I P (m+1) × Vec)) :
    rev e ∈ MinorWord.usable X (arrows r A Y i C) (source r) (target r) ↔
      e ∈ MinorWord.usable X (arrows r A Y i C) (source r) (target r) := by
  simp only [MinorWord.usable, Finset.mem_filter, mem_arrows, source_rev, target_rev]
  exact and_congr_right fun _ => and_comm

end BPSW.MinorArrowReverse

#check @BPSW.MinorArrowReverse.rev_rev
#check @BPSW.MinorArrowReverse.source_rev
#check @BPSW.MinorArrowReverse.target_rev
#check @BPSW.MinorArrowReverse.mem_arrows
#check @BPSW.MinorArrowReverse.use_rev
#print axioms BPSW.MinorArrowReverse.rev_rev
#print axioms BPSW.MinorArrowReverse.source_rev
#print axioms BPSW.MinorArrowReverse.target_rev
#print axioms BPSW.MinorArrowReverse.mem_arrows
#print axioms BPSW.MinorArrowReverse.use_rev
