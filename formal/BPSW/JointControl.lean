import BPSW.JointData
import BPSW.NumberCost
import BPSW.NumberWindow

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointControl

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

theorem control :
    ∃ C : HitTorsion.Control x.V, ∀ j, C.cap j ≤ 2^(fee o M*k o m)*j^(E o m+1) := by
  have he := (weights o u.smalls.hm).2.1
  have hv : x.V ≤ 2^((fee o M*k o m)*(2*(2*E o m))) := by
    rw [u.shape.V]
    apply Nat.pow_le_pow_right (by decide)
    change M*(k o m)^2 ≤ _
    have hh := congrArg (fun q => M*k o m*q) (exacts o m).2.1
    unfold fee
    linarith only [hh,Nat.zero_le (M*(k o m)^2)]
  exact ⟨NumberCost.control x.V (2*E o m) (fee o M*k o m) (E o m+1)
    (by positivity) hv (by omega),fun _ => le_rfl⟩

theorem window :
    1000*Real.log (↑(2^Pbit o m:ℕ):ℝ) ≤ Real.log (↑(X s m+1:ℕ):ℝ) ∧
    100*Real.log 2 ≤ Real.log (↑(2^(64*rho o m):ℕ):ℝ)/3 ∧
    100*Real.log (↑(X s m+1:ℕ):ℝ) ≤ Real.log (↑(2^(64*rho o m):ℕ):ℝ) ∧
    23*Real.log ((2:ℝ)^win o m*(↑(2^(64*rho o m):ℕ):ℝ)) /
      (10*Real.log (↑(X s m+1:ℕ):ℝ))+1 ≤ (↑(X s m+1:ℕ):ℝ)^(1/200:ℝ) ∧
    (SieveDyadic.hi (v o m):ℝ)^4 ≤ 2^win o m*(↑(2^(64*rho o m):ℕ):ℝ) := by
  obtain ⟨hx,hp,_,_,hn⟩ := JointData.bounds o u
  obtain ⟨_,_,ht,hq,_⟩ := JointHeight.bounds o u.smalls.hm
  have hh : 2^(1000*Pbit o m) ≤ X s m+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (Nat.le_succ _)
  have he : 2 ≤ X s m+1 := (Nat.le_self_pow (by omega : 1000*Pbit o m ≠ 0) _).trans hh
  have hr := u.more.hρ
  have hv := u.smalls.hv
  have hu := (exacts o m).1
  have hi := u.more.hB
  have hK : 2*k o m ≤ rho o m := by linarith only [hr,Nat.zero_le (o.C*k o m)]
  have hs : (X s m+1)^100 ≤ 2^(64*rho o m) := by
    refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h1,h2,h3⟩ := NumberWindow.range hh (by omega) (by omega) hs
  refine ⟨h1,h2,h3,NumberWindow.cover he ?_,NumberWindow.big ?_⟩
  · have hm := u.smalls.tag
    have hl : 3*(win o m+64*rho o m)+1 ≤ (2^Pbit o m)^3 := by
      have ha : 2 ≤ 2^Pbit o m := Nat.le_self_pow (by omega) _
      have hb := Nat.pow_le_pow_left ha 2
      rw [pow_succ _ 2]
      have ht' : win o m+64*rho o m ≤ 2^Pbit o m := by omega
      nlinarith only [ht',ha,hb,Nat.mul_le_mul_right (2^Pbit o m) hb]
    exact (Nat.pow_le_pow_left hl _).trans (le_trans (by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.zero_le (Pbit o m)])) hh)
  · have hs' : 2*v o m^7 ≤ v o m^8 := by
      rw [pow_succ' _ 7]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [SieveDyadic.bits,win]
    linarith only [hs',Nat.zero_le (amb o*v o m^8),Nat.zero_le (rho o m)]

end BPSW.JointControl

#check @BPSW.JointControl.control
#check @BPSW.JointControl.window
#print axioms BPSW.JointControl.control
#print axioms BPSW.JointControl.window
