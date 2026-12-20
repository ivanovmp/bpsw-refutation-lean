import BPSW.JointData
import BPSW.JointPlan
import BPSW.JointBand
import BPSW.JointCheck
import BPSW.JointControl
import BPSW.JointQuota

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointTest

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open BPSW.CutoffMenu

theorem test {J : ℕ} (a : Menu J) (i : Fin J)
    (ht : threshold o M ≤ a.n i) (h : Entry o m (a.n i) (a.E i))
    (hv : 4*4410000 ≤ v o m) :
    Nonempty (CleanPackage.Test x a (cutoff o) (W s m) (v o m) (amb o) i) := by
  let l := JointPlan.make o u (a.n i)
  obtain ⟨C,hC⟩ := JointControl.control o u
  obtain ⟨hc,hl⟩ := JointQuota.costs o u h ht hv C hC
  obtain ⟨hb⟩ := LineCover.cover (JointBand.fit o u) C hC l rfl rfl
  obtain ⟨hm⟩ := JointCheck.build o u h l rfl (by rw [u.shape.top]; rfl)
    (by rw [u.shape.top]; rfl) rfl rfl
  obtain ⟨h1,h2,h3,h4,h5⟩ := JointControl.window o u
  exact ⟨⟨2^(64*rho o m),l,JointPlan.atIndex o u a i h,C,hb,hm,
    CleanNeeds.limit a (cutoff o) i,le_rfl,hc,win o m,
    Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h.hp,
    u.shape.top.symm.le,h1,h2,h3,h4,h5,hl⟩⟩

end BPSW.JointTest

#check @BPSW.JointTest.test
#print axioms BPSW.JointTest.test
