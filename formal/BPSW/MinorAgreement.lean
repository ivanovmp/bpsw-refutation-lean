import BPSW.MinorVisitedPrimes
import BPSW.MinorEnvironment
import BPSW.MinorCylinder

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAgreement


open BPSW.MinorEnvironment BPSW.MinorPlace BPSW.MinorVisitedPrimes
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}
variable {W : Finset (Place I P m)} {w v : Env I P}

def agree (W : Finset (Place I P m)) (w : Env I P) := ∀ a ∈ W, observed a w

theorem sub (W : Finset (Place I P m)) : support W ⊆ pool I P := by
  intro p hp
  obtain ⟨a,_,i,j,rfl⟩ := mem_support.mp hp
  exact (index a.1 i j).property

theorem agree_iff (hw : agree W w) :
    agree W v ↔ ∀ p : ↥(pool I P), p.val ∈ support W → v p = w p := by
  constructor
  · intro hv p hp
    obtain ⟨a,ha,i,j,he⟩ := mem_support.mp hp
    have hh : p = index a.1 i j := Subtype.ext he
    rw [hh]
    exact (hv a ha i j).trans (hw a ha i j).symm
  intro h a ha i j
  exact (h (index a.1 i j) (mem_support.mpr ⟨a,ha,i,j,rfl⟩)).trans (hw a ha i j)

noncomputable def density (W : Finset (Place I P m)) : ℝ :=
  ∏ p ∈ support W, 1/((p:ℝ)+1)

theorem fraction (hw : agree W w) :
    (((Finset.univ : Finset (Env I P)).filter (agree W)).card:ℝ) /
      (Finset.univ : Finset (Env I P)).card = density W := by
  have e : (Finset.univ : Finset (Env I P)).filter (agree W) =
      (Finset.univ : Finset (Env I P)).filter
        (fun v => ∀ p : ↥(pool I P), p.val ∈ support W → v p = w p) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, agree_iff hw]
  rw [e]
  exact MinorCylinder.fraction (pool I P) (support W) (sub W) w

end BPSW.MinorAgreement

#check @BPSW.MinorAgreement.sub
#check @BPSW.MinorAgreement.agree_iff
#check @BPSW.MinorAgreement.fraction
#print axioms BPSW.MinorAgreement.sub
#print axioms BPSW.MinorAgreement.agree_iff
#print axioms BPSW.MinorAgreement.fraction
