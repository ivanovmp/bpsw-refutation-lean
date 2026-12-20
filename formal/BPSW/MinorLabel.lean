import BPSW.MinorAngular

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorLabel


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

abbrev Label (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := (ℕ × ℕ) × Draw I P m × ℤ
abbrev Arrow (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Label I P m × Vec × Vec

def source (r : ℕ → Tags I P) (a : Arrow I P m) : Arr I P (m+1) × Vec :=
  (fill a.1.2.1.1 a.1.2.1.2 (r a.1.1.2),a.2.1)
def target (r : ℕ → Tags I P) (a : Arrow I P m) : Arr I P (m+1) × Vec :=
  (fill a.1.2.1.1 a.1.2.1.2 (r a.1.1.1),a.2.2)

def shape (r : ℕ → Tags I P) (i : ℕ) (a : Arrow I P m) :=
  Nat.log 2 (total a.1.2.1.2) = i ∧
  accept (r a.1.1.1) (r a.1.1.2) a.1.2.1 ∧
  MinorLine.det a.2.1 a.2.2 = (total a.1.2.1.2:ℤ) * a.1.2.2

noncomputable def arrows (r : ℕ → Tags I P) (A : Finset ℕ) (Y i : ℕ) (C : Finset Vec) :
    Finset (Arrow I P m) :=
  ((PairOverlap.good A ×ˢ (Finset.univ ×ˢ MinorKernel.window Y)) ×ˢ (C ×ˢ C)).filter (shape r i)

noncomputable def factor (b Y i : ℕ) (a : Arrow I P m) : ℂ :=
  rate i a.1.2.1 * MinorKernel.κ b Y (a.1.2.2-a.1.1.2+a.1.1.1)

def point (g : Root) (x : Vertex I P m) : Vec :=
  MinorFrame.back g (((pos x).1:ℤ),((pos x).2:ℤ))

def forward (r : ℕ → Tags I P) (g : Root) (e : Edge I P m) : Arrow I P m :=
  ((e.1,e.2.2,z e),point g (left r e),point g (right r e))

theorem weight (r : ℕ → Tags I P) (g : Root) (b Y i : ℕ) (e : Edge I P m) :
    factor b Y i (forward r g e) = scalar b Y i e := rfl

theorem endpoints (r : ℕ → Tags I P) (g : Root) (e : Edge I P m) :
    source r (forward r g e) = ((left r e).1,point g (left r e)) ∧
    target r (forward r g e) = ((right r e).1,point g (right r e)) := ⟨rfl,rfl⟩

end BPSW.MinorLabel

#check @BPSW.MinorLabel.weight
#check @BPSW.MinorLabel.endpoints
#print axioms BPSW.MinorLabel.weight
#print axioms BPSW.MinorLabel.endpoints
