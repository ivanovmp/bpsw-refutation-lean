import BPSW.JointHeight

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointGrowth

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
include o

theorem poly (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*(bits s m+1)^b ≤ W s m := by
  filter_upwards [growth o.toParameters (↑(a*2^b:ℕ):ℝ) b,eventually_ge_atTop 1]
    with m hh hm
  have ht := (initial o.toParameters hm).2.1
  refine (Nat.mul_le_mul_left a (Nat.pow_le_pow_left
    (show bits s m+1 ≤ 2*bits s m by omega) b)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact_mod_cast hh

theorem floor (hm : 0 < m) :
    m ≤ step s m ∧ step s m ≤ bits s m ∧ m ≤ W s m ∧ W s m ≤ v o m ∧
    v o m ≤ k o m ∧ 2*v o m^7+1 ≤ order o m := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  obtain ⟨hw,_,hl,_⟩ := initial o.toParameters hm
  have he : step s m ≤ bits s m := by
    rw [(powers s m).1]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr := (positive o).1
  have hv : W s m ≤ v o m := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hk : v o m ≤ k o m := by
    rw [(JointGrid.lengths o m).2.1]
    have := o.hA
    exact (Nat.le_self_pow (by decide : 7 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨hl,he,hl.trans (Nat.lt_two_pow_self (n := step s m)).le,hv,hk,?_⟩
  have hc := o.hc
  have hA := o.hA
  have hr' : 3000*o.c ≤ mulR o := by
    have hh : 1 ≤ 24*s := by omega
    unfold mulR
    linarith only [Nat.mul_le_mul_left o.c hh,hc]
  have hu : 3000*o.c ≤ o.A*mulR o*W s m^100 :=
    (hr'.trans (Nat.le_mul_of_pos_left _ hA)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hi : 1 ≤ v o m^7 := Nat.one_le_pow _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*o.c by positivity)
  unfold order
  linarith only [(JointGrid.lengths o m).2,(exacts o m).2.1,
    Nat.mul_le_mul_right (v o m^7) hu,Nat.mul_le_mul_left o.c hi]

theorem lower (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*k o m ≤ rho o m := by
  filter_upwards [eventually_ge_atTop (a*o.A*(64*4410000)),eventually_ge_atTop 1]
    with m hh hm
  obtain ⟨hl,he,_⟩ := floor o hm
  have hn : a*o.A*(64*4410000) ≤ bits s m+1 := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (bits s m))
  have hs := congrArg (fun q => a*q) (JointGrid.lengths o m).1
  have hv := congrArg (fun q => a*o.A*q) (exacts o m).1
  linarith only [hs,hv,Nat.mul_le_mul_right (rho o m) hn]

omit o in
theorem far (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*m^b ≤ 2^m := by
  filter_upwards [SieveDyadic.dominates (a:ℝ) b] with m hh
  exact_mod_cast hh

theorem grows :
    Tendsto (v o) atTop atTop ∧ Tendsto (k o) atTop atTop ∧ Tendsto (rho o) atTop atTop := by
  have hv : Tendsto (v o) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨_,_,hh,ht,_⟩ := floor o hm
    exact hh.trans ht
  have hk : Tendsto (k o) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hv
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (floor o hm).2.2.2.2.1
  refine ⟨hv,hk,tendsto_atTop_mono' atTop ?_ hk⟩
  filter_upwards [lower o 1] with m hm
  simpa only [one_mul] using hm

end BPSW.JointGrowth

#check @BPSW.JointGrowth.poly
#check @BPSW.JointGrowth.floor
#check @BPSW.JointGrowth.lower
#check @BPSW.JointGrowth.far
#check @BPSW.JointGrowth.grows
#print axioms BPSW.JointGrowth.poly
#print axioms BPSW.JointGrowth.floor
#print axioms BPSW.JointGrowth.lower
#print axioms BPSW.JointGrowth.far
#print axioms BPSW.JointGrowth.grows
