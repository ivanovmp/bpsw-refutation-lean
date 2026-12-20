import BPSW.MinorAgreement

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRepresentative


open BPSW.MinorAgreement BPSW.MinorEnvironment BPSW.MinorVisitedPrimes
open BPSW.MinorFrame BPSW.MinorLine BPSW.MinorPlace BPSW.MinorProjective
open BPSW.BandFamily
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b : ℕ}
variable {W : Finset (Place I P m)} {w : Env I P}

def represents (W : Finset (Place I P m)) (w : Env I P) (z : ℕ → Vec) :=
  ∀ p ∈ support W, primitive (z p) ∧ ∀ h : p ∈ pool I P, w ⟨p,h⟩ = code p (z p)

theorem choose (hw : agree W w) (hp : ∀ a ∈ W, primitive a.2) :
    ∃ z, represents W w z := by
  have h : ∀ p, ∃ v, p ∈ support W →
      primitive v ∧ ∀ h : p ∈ pool I P, w ⟨p,h⟩ = code p v := by
    intro p
    by_cases ht : p ∈ support W
    · obtain ⟨a,ha,i,j,rfl⟩ := mem_support.mp ht
      exact ⟨a.2,fun _ => ⟨hp _ ha,fun _ => hw a ha i j⟩⟩
    exact ⟨(0,0),fun h => (ht h).elim⟩
  exact ⟨fun p => (h p).choose,fun p => (h p).choose_spec⟩

def lines (T : Finset ℕ) (z : ℕ → Vec) (u c : ℤ) :=
  ∀ p ∈ T, (p:ℤ) ∣ dot u c (z p)

theorem lines_iff (hf : Family J b I P) (hw : agree W w)
    {z : ℕ → Vec} (hz : represents W w z) {u c : ℤ} (hc : primitive (u,c)) :
    agree W (actual I P u c) ↔ lines (support W) z u c := by
  rw [agree_iff hw]
  constructor
  · intro h p hp
    have ht := MinorAgreement.sub W hp
    rw [MinorProjective.line (MinorVisitedPrimes.prime hf hp) (hz p hp).1 hc,
      ← (hz p hp).2 ht]
    exact (h ⟨p,ht⟩ hp).symm
  intro p hp ht
  exact ((hz hp.val ht).2 hp.property |>.trans
    ((MinorProjective.line (MinorVisitedPrimes.prime hf ht) (hz hp.val ht).1 hc).mp
      (p hp.val ht))).symm

end BPSW.MinorRepresentative

#check @BPSW.MinorRepresentative.choose
#check @BPSW.MinorRepresentative.lines_iff
#print axioms BPSW.MinorRepresentative.choose
#print axioms BPSW.MinorRepresentative.lines_iff
