import BPSW.JointTest

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointClosure

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
open BPSW.JointData BPSW.JointItem

include o in
theorem compatible : NumberTests.Compatible s d r := by
  refine ⟨cutoff o,?_,?_⟩
  · unfold cutoff
    linarith only [Nat.mul_pos o.hC o.hc]
  intro R M _ _
  refine ⟨F o,threshold o M,(positive o).2.1,?_⟩
  intro J a h
  refine ⟨amb o,?_⟩
  filter_upwards [JointData.eventual o R M,entries o a,eventually_ge_atTop (4*4410000)]
    with m hu he hm
  obtain ⟨_,_,hw,hv,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  refine ⟨v o m,freq o m,k o m/50,2^Pbit o m,hw.trans hv,?_⟩
  exact fun x hx i => JointTest.test o (hu x hx) a i (h i) (he i) (hm.trans (hw.trans hv))

theorem budget : NumberTests.Budget :=
  JointBase.enough fun _ _ _ a => compatible a

theorem not_correct_ss (h : BoxClosure.PrimeMass) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  NumberTests.not_correct_ss h budget

end BPSW.JointClosure

#check @BPSW.JointClosure.compatible
#check @BPSW.JointClosure.budget
#check @BPSW.JointClosure.not_correct_ss
#print axioms BPSW.JointClosure.compatible
#print axioms BPSW.JointClosure.budget
#print axioms BPSW.JointClosure.not_correct_ss
