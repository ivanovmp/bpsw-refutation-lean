import BPSW.MinorGroup
import BPSW.MinorSwitch

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 300000
open scoped BigOperators Classical


namespace BPSW.MinorTemplate


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorTarget BPSW.MinorNormal BPSW.MinorTransfer BPSW.MinorVisits
open BPSW.MinorPaired BPSW.MinorForward

noncomputable def base (I : Finset ℕ) (P : ℕ → Finset ℕ) (m Z : ℕ) : Finset (Place I P m) :=
  (Finset.univ ×ˢ clip Z).filter fun a => MinorArray.Unique a.1 ∧ MinorFrame.primitive a.2

abbrev Template (I : Finset ℕ) (P : ℕ → Finset ℕ) (m n : ℕ) :=
  Word (Arrow I P m) n × Word (Arrow I P m) n

noncomputable def family (r : ℕ → Tags I P) (m n y i : ℕ) : Finset (Template I P m n) :=
  pinned (base I P (m+1) (span n i (2^y)))
    (arrows r (tags I P y) (2^y) i (clip (span n i (2^y)))) (source r) (target r) finish n

noncomputable def visitsOf (r : ℕ → Tags I P) (z : Template I P m n) :=
  visits (source r) (target r) z

noncomputable def jointCount {α γ : Type} (G : Finset γ) (D : γ → Finset α)
    (W : Finset α) := (G.filter fun g => W ⊆ D g).card

noncomputable def tally (J b y i L V : ℕ) (r : ℕ → Tags I P) (z : Template I P m n) :=
  jointCount (roots (2^i*2^y*L) V)
    (fun g => nodes J b y L V (span n i (2^y)) (2^i*2^y*L) g I P m) (visitsOf r z)

noncomputable def amp (b y i : ℕ) (z : Template I P m n) :=
  amplitude (MinorFactor.mass I P (m+1)) (factor b (2^y) i) z

theorem sub (J b y L V Z U : ℕ) (g : Root) (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :
    nodes J b y L V Z U g I P m ⊆ base I P (m+1) Z := by
  intro a ha
  obtain ⟨hb,hu,hp,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
  exact Finset.mem_filter.mpr ⟨hb,hu,hp⟩

theorem moment_eq (hf : Family J b I P) (hL : 0 < L) (hV : 0 < V)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (i n : ℕ) :
    (ret (MinorFixed.tests J b y) r b y i L V (n+1):ℂ) =
    ∑ z ∈ family r (width b) n y i, (tally J b y i L V r z:ℂ)*amp b y i z := by
  rw [MinorGroup.moment hf hL hV hr]
  have hs := MinorSwitch.swap (roots (2^i*2^y*L) V)
    (fun g => nodes J b y L V (span n i (2^y)) (2^i*2^y*L) g I P (width b))
    (fun g _ => sub J b y L V (span n i (2^y)) (2^i*2^y*L) g I P (width b))
    (arrows (m:=width b) r (tags I P y) (2^y) i (clip (span n i (2^y))))
    (source r) (target r) finish n (amp b y i)
  unfold MinorChange.value
  exact hs

end BPSW.MinorTemplate

#check @BPSW.MinorTemplate.sub
#check @BPSW.MinorTemplate.moment_eq
#print axioms BPSW.MinorTemplate.sub
#print axioms BPSW.MinorTemplate.moment_eq
