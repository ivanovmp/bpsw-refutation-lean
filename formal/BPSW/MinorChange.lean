import BPSW.MinorForward
import BPSW.MinorBackward

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorChange


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorTarget BPSW.MinorRecode BPSW.MinorPaired

noncomputable def value (J b y L V U i Y n : ℕ) (g : Root)
    (A : Finset ℕ) (r : ℕ → Tags I P) (w : ℝ) : ℂ :=
  ∑ z ∈ pinned (nodes J b y L V (MinorForward.span n i Y) U g I P (width b))
    (arrows r A Y i (clip (MinorForward.span n i Y))) (source r) (target r) finish n,
      amplitude w (factor b Y i) z

theorem change_root (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y n : ℕ) (w : ℝ) :
    (∑ z ∈ pinned (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g) n, amplitude w (scalar b Y i) z) =
      value J b y L V U i Y n g A r w := by
  have h1 := MinorForward.maps hU hV hg hf hr y i L Y n
  have h2 := MinorBackward.maps hU hV hg hf hr y i L Y (MinorForward.span n i Y) n
  have h3 := MinorBackward.undo hU hV hg hf hr y i L Y (MinorForward.span n i Y) n
  unfold value
  refine Finset.sum_bij' (fun z _ => liftPair (forward r g) z)
    (fun z _ => liftPair (backward r g) z)
    (fun _ hz => MinorRecode.pair h1 hz) (fun _ hz => MinorRecode.pair h2 hz)
    (fun _ hz => MinorRecode.inverse ?_ hz)
    (fun _ hz => MinorRecode.inverse h3 hz)
    (fun _ hz => (MinorRecode.weight w ?_ hz).symm)
  · exact fun p _ _ l => back_forward hU hV hg hf r (p l)
  exact fun p _ _ l => MinorLabel.weight r g b Y i (p l)

end BPSW.MinorChange

#check @BPSW.MinorChange.change_root
#print axioms BPSW.MinorChange.change_root
