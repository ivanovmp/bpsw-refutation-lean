import BPSW.JointGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointHeight

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
include o

theorem bounds (hm : 0 < m) :
    0 < step s m ∧ bits s m + 1 ≤ 9*s*step s m ∧
    1000*Pbit o m ≤ bits s m ∧ 0 < Pbit o m ∧
    10000*o.c*Hbit o m ≤ Pbit o m ∧ 7000*Pbit o m ≤ step s m*r := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  have hw : 0 < step s m := by unfold step; positivity
  have hp := o.hP
  rw [(powers s m).1,Pbit,Hbit]
  exact ⟨hw,by linarith only [Nat.mul_pos hs hw],
    by linarith only [Nat.mul_le_mul_right (step s m) o.upper],by positivity,
    by linarith only [Nat.mul_le_mul_right (step s m) o.hP'],
    by linarith only [Nat.mul_le_mul_right (step s m) o.large]⟩

theorem high (m : ℕ) : 6*(Hbit o m*k o m) ≤ rho o m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*4410000*(bits s m+1) by positivity)
  have he := Nat.mul_le_mul_right (step s m*v o m^8) o.high
  have hw := congrArg (fun q => o.H*step s m*q) (JointGrid.lengths o m).1
  have hh := congrArg (fun q => q*(bits s m+1)) (exacts o m).1
  have hb := congrArg (fun q => q*v o m^8) (powers s m).1
  unfold Hbit
  linarith only [he,hw,hh,hb,Nat.zero_le (v o m^8)]

theorem master (hm : 0 < m) (hv : 4 ≤ v o m) :
    2*SieveDyadic.bits (v o m) ≤ Ubit o m*o.B*k o m := by
  have he : 2*SieveDyadic.bits (v o m) ≤ 3*v o m^8 := by
    rw [SieveDyadic.bits,pow_succ _ 7]
    linarith only [Nat.mul_le_mul_left (v o m^7) hv]
  refine he.trans ?_
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (bits s m))
  have hl := Nat.mul_le_mul_right (step s m*v o m^8) o.master
  have ht := Nat.mul_le_mul_right (v o m^8) (bounds o hm).2.1
  have hw := congrArg (fun q => o.U*step s m*o.B*q) (JointGrid.lengths o m).1
  unfold Ubit
  linarith only [hl,ht,hw,Nat.zero_le (s*step s m*v o m^8)]

theorem top (hm : 0 < m) (hv : 4 ≤ v o m) :
    16*SieveDyadic.bits (v o m) ≤ Pbit o m*freq o m := by
  have he : 16*SieveDyadic.bits (v o m) ≤ 24*v o m^8 := by
    rw [SieveDyadic.bits,pow_succ _ 7]
    linarith only [Nat.mul_le_mul_left (v o m^7) hv]
  refine he.trans ?_
  have hc := o.hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < o.c*(bits s m+1) by positivity)
  have hl := congrArg (fun q => q*(step s m*v o m^8)) o.slots
  have ht := Nat.mul_le_mul_right (o.c*v o m^8) (bounds o hm).2.1
  have hw := congrArg (fun q => o.P*step s m*q) (JointGrid.lengths o m).1
  have hs : k o m ≤ 2*o.c*freq o m := by
    have hh : 1 ≤ freq o m := by
      have := (weights o hm).2.1
      unfold freq order; omega
    rw [(weights o hm).2.2.2.1]
    linarith only [Nat.mul_le_mul_left o.c hh]
  have hi := Nat.mul_le_mul_right (o.P*step s m*(bits s m+1)) hs
  unfold Pbit
  linarith only [hl,ht,hw,hi,Nat.zero_le (o.c*s*step s m*v o m^8)]

theorem plan (hm : 0 < m) :
    Ubit o m*(o.C*k o m)+(bits s m+1)*(slope o m-1) ≤ Hbit o m*k o m := by
  have he := Nat.mul_le_mul_left (bits s m+1) (Nat.sub_le (slope o m) 1)
  have hh := Nat.mul_le_mul_right (slope o m) (bounds o hm).2.1
  have hs := congrArg (fun q => step s m*q) (exacts o m).2.2
  have hl := congrArg (fun q => step s m*q*k o m) o.hH
  unfold Ubit Hbit
  linarith only [he,hh,hs,hl,Nat.zero_le (step s m*o.H*k o m)]

end BPSW.JointHeight

#check @BPSW.JointHeight.bounds
#check @BPSW.JointHeight.high
#check @BPSW.JointHeight.master
#check @BPSW.JointHeight.top
#check @BPSW.JointHeight.plan
#print axioms BPSW.JointHeight.bounds
#print axioms BPSW.JointHeight.high
#print axioms BPSW.JointHeight.master
#print axioms BPSW.JointHeight.top
#print axioms BPSW.JointHeight.plan
