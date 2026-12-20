import BPSW.MinorGraph
import BPSW.MinorFixed
import BPSW.MinorFrame

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAngular


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

def check (J b y : ℕ) (s d : ℤ) (X : Arr I P (m+1)) (u : Vec) :=
  MinorFilter.OK (MinorMenu.data J b y X) (fun j Q => MinorLine.Bad u s d j 1 Q)

def allow (F : Tests I P m) (x : Vertex I P m) := F x.1 (pos x).1 (pos x).2

theorem physical (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (J b y : ℕ) (x : Vertex I P (MinorTarget.width b+1)) (u : Vec)
    (hx : MinorFrame.act g u = (((pos x).1:ℤ),((pos x).2:ℤ))) :
    allow (MinorFixed.tests J b y) x ↔ check J b y g.2.1 g.2.2 x.1 u := by
  have hf : MinorFilter.probe (pos x).1 (pos x).2 =
      (fun j Q => MinorLine.Bad u g.2.1 g.2.2 j 1 Q) := by
    funext j Q
    exact propext (MinorLine.physical (MinorRoot.det hU hV hg)
      (congrArg Prod.fst hx) (congrArg Prod.snd hx) j 1 Q)
  unfold allow MinorFixed.tests check
  rw [hf]

theorem test_iff (F : Tests I P (m+1)) (r : ℕ → Tags I P) (e : Edge I P m) :
    test F (r e.1.1) (r e.1.2) e.2.2 e.2.1 ↔
    allow F (left r e) ∧ allow F (right r e) := by
  simp only [test,pass,allow,left,right,rev,Prod.fst_swap,Prod.snd_swap,pos,total_fill]

end BPSW.MinorAngular

#check @BPSW.MinorAngular.physical
#check @BPSW.MinorAngular.test_iff
#print axioms BPSW.MinorAngular.physical
#print axioms BPSW.MinorAngular.test_iff
