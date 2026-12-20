import BPSW.JointData
import BPSW.NumberIndex

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointPlan

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open BPSW.CutoffMenu

theorem cap : CleanScale.cap x ≤ 3*x.t := by
  have he : x.target = (x.t:ℝ) := by rw [u.shape.target,u.shape.t]
  rw [CleanScale.cap,he]
  linarith only [Nat.cast_nonneg (α := ℝ) x.t]

theorem height :
    (2^Ubit o m)^x.K * (X s m+1)^(slope o m-1) ≤ 2^(Hbit o m*k o m) ∧
    X s m+1 ≤ 2^(64*rho o m) ∧
    SieveDyadic.hi (v o m)^2 ≤ (2^(64*rho o m))^(4*4410000) := by
  have hx := (JointData.bounds o u).1
  have hn := (JointData.bounds o u).2.2.2.2
  have hr : k o m ≤ rho o m :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*(o.C+1) by positivity)).trans u.more.hρ
  have hv := u.smalls.hv
  have he := (exacts o m).1
  refine ⟨?_,hx.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,u.shape.K,← o.order_eq]
    exact Nat.pow_le_pow_right (by decide) (JointHeight.plan o u.smalls.hm)
  rw [SieveDyadic.hi,← pow_mul,← pow_mul,SieveDyadic.bits]
  have hw : 2*v o m^7 ≤ v o m^8 := by
    rw [pow_succ' _ 7]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def make (i : ℕ) : CleanScale.Plan x (v o m) (2^(64*rho o m)) :=
  NumberPlan.make x (v o m) (2^(64*rho o m)) (2^Pbit o m) (2^i)
    (2^(base o M*k o m)) (2^(Hbit o m*k o m)) (slope o m) (2^Ubit o m)
    (2^(v o m^8-i*order o m)) ((bits s m+1)*x.K) (4*4410000)
    ((↑((2^Pbit o m)^3072:ℕ):ℝ)/x.t)
    (Nat.one_le_pow _ _ (by decide)) (by positivity) (cap o u)
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (JointData.bounds o u).1 _)
    (height o u).1 (height o u).2.1 (height o u).2.2

theorem atIndex {J : ℕ} (s' : Menu J) (i : Fin J) (h : Entry o m (s'.n i) (s'.E i)) :
    CleanScale.At (make o u (s'.n i)) s' (W s m) i := by
  have hw := u.smalls.hw
  have hw' : 0 < W s m := by omega
  have he := (JointData.bounds o u).2.1
  have ht := (JointData.bounds o u).2.2.1
  have h2 : W s m^2 ≤ 2^Pbit o m :=
    (Nat.pow_le_pow_right hw' (by decide : 2 ≤ 1000)).trans he
  have h1 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h2
  have hx : 192 ≤ 2^Pbit o m := by
    refine le_trans (show 192 ≤ 10^3 by decide) ?_
    exact ((Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right hw'
      (by decide : 3 ≤ 1000))).trans he
  refine NumberIndex.check x (make o u (s'.n i)) s' i hx hw' (cap o u) le_rfl rfl rfl rfl
    (JointData.ceiling o u) ?_ (h.he.trans h1) ?_ ?_ ?_
  · rw [CleanScale.exponent]
    exact (Nat.mul_le_mul_right _ h.hA).trans (by rw [← sq]; exact h2)
  · rw [show (make o u (s'.n i)).width = 4*4410000 by rfl]
    exact h.hb.trans h1
  · change 1+v o m+(bits s m+1)*x.K+2*SieveDyadic.bits (v o m) ≤ _
    have hl : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
    rw [hl,mul_comm (bits s m+1), (JointGrid.lengths o m).2.2]
    exact u.smalls.idx.trans he
  · rw [u.shape.t]; exact ht

end BPSW.JointPlan

#check @BPSW.JointPlan.cap
#check @BPSW.JointPlan.height
#check @BPSW.JointPlan.make
#check @BPSW.JointPlan.atIndex
#print axioms BPSW.JointPlan.cap
#print axioms BPSW.JointPlan.height
#print axioms BPSW.JointPlan.make
#print axioms BPSW.JointPlan.atIndex
