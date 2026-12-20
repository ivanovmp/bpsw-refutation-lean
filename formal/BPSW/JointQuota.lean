import BPSW.JointData
import BPSW.NumberQuota

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointQuota

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

theorem range :
    k o m ≤ rho o m ∧ 100*(bits s m+1) ≤ 64*rho o m ∧
    bits s m+1 ≤ v o m^8 ∧ x.K ≤ v o m^9 ∧
    (bits s m+1)*x.K ≤ SieveDyadic.bits (v o m)*amb o ∧
    v o m^30 ≤ Z s d m := by
  have hr : k o m ≤ rho o m :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*(o.C+1) by positivity)).trans u.more.hρ
  have hh := u.more.hρ
  have hx := (JointData.bounds o u).2.2.2.2
  have hw := u.smalls.hw
  have hb := (exacts o m).1
  have hk : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
  have he : x.K*(bits s m+1) = amb o*v o m^8 := by
    rw [hk]; exact (JointGrid.lengths o m).2.2
  refine ⟨hr,by linarith only [hh,hx,Nat.zero_le (o.C*k o m),Nat.zero_le (k o m)],
    by omega,?_,?_,?_⟩
  · rw [pow_succ' _ 8]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (he.le.trans (Nat.mul_le_mul_right _ u.more.hK))
  · rw [mul_comm _ x.K,he,mul_comm (amb o)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine (Nat.pow_le_pow_left u.smalls.hv' 30).trans ?_
    rw [← pow_mul,W,← pow_mul,(JointAmp.place o m).2]
    exact Nat.pow_le_pow_right (by decide)
      (by linarith only [(JointAmp.place o m).1,Nat.zero_le (step s m)])

theorem costs {i e : ℕ} (a : Entry o m i e) (hi : threshold o M ≤ i)
    (hv : 4*4410000 ≤ v o m) (C : HitTorsion.Control x.V)
    (hc : ∀ j, C.cap j ≤ 2^(fee o M*k o m)*j^(E o m+1)) :
    CleanNeeds.Bounds x (v o m) (amb o) (2^(64*rho o m)) (2^(base o M*k o m))
      (2^(v o m^8-i*order o m)+2^(v o m^8-i*order o m)) (2^(i/cutoff o+1)) ∧
    SieveMixBuild.price C (CleanNeeds.ceiling x) x.K (2^(base o M*k o m)) (2^(Hbit o m*k o m))
      (2^i) (2^Pbit o m) x.s (SieveDyadic.hi (v o m)) (4*4410000)
      (2^(64*rho o m)) (win o m) ≤ (↑(2^(v o m^8-i*order o m):ℕ):ℝ) := by
  have hm := u.smalls.hm
  obtain ⟨hr,_,hn,hk,hj,hz⟩ := range o u
  obtain ⟨hi',ha,hs,hlo⟩ := rate o hm hi u.more.hsize
  obtain ⟨_,_,_,hk',hzu,_⟩ := weights o hm
  obtain ⟨_,_,hw,hv',_,ht⟩ := JointGrowth.floor o hm
  have he : freq o m+1 ≤ k o m := (Nat.le_mul_of_pos_left _ o.hc).trans_eq hk'.symm
  have hK : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
  have hp := u.smalls.hp
  have hpay := u.paid
  have ht' := Nat.le_self_pow (by decide : 7 ≠ 0) (v o m)
  have ho : order o m ≤ k o m := by unfold freq at he; omega
  have hsize : 5+2*Pbit o m+(3+(bits s m+1)*CutoffPaid.count x) ≤ k o m := by
    unfold freq at he; omega
  refine NumberQuota.build x C (JointData.bounds o u).1 hn rfl u.paid u.more.hv hk hz hj
    (exacts o m).1 u.more.hr u.more.hB hc hi' a.hp (u.shape.mix.trans hzu)
    ?_ ?_ (by rw [hK]; exact hs) (by rw [hK]; exact ha) hsize ?_
    (by rw [hK]; exact hlo) ht (JointHeight.high o m) ?_ ?_
  · unfold order at ht ⊢
    omega
  · have hh := JointHeight.top o hm u.smalls.hv
    have hh' := (exacts o m).1
    rw [u.shape.mix]
    unfold SieveDyadic.bits at hh ⊢
    omega
  · omega
  · rw [hK]
    linarith only [hsize,u.more.hρ,Nat.zero_le (Pbit o m)]
  · have := a.large
    linarith only [this,ht,ho,Nat.mul_le_mul_left i ho,Nat.zero_le (rho o m)]

end BPSW.JointQuota

#check @BPSW.JointQuota.range
#check @BPSW.JointQuota.costs
#print axioms BPSW.JointQuota.range
#print axioms BPSW.JointQuota.costs
