import BPSW.JointData
import BPSW.LineCover

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointBand

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

theorem fit :
    LineCover.Fit x d (bits s m/(2*d)) (k o m) (bits s m+1) (win o m)
      (v o m) (fee o M*k o m) o.c (Pbit o m) (Hbit o m) (base o M) (E o m+1) := by
  obtain ⟨hx,hp,_,_,hn⟩ := JointData.bounds o u
  obtain ⟨_,_,ht,hq,hb,_⟩ := JointHeight.bounds o u.smalls.hm
  obtain ⟨_,he,_,hk,_,hτ⟩ := weights o u.smalls.hm
  have hh := u.shape
  have hd := o.big
  have ha := (BoxDyadic.lengths o.toParameters m).2.1
  have hl := (initial o.toParameters u.smalls.hm).2.1
  have hc := o.hc
  have hpk : Pbit o m ≤ k o m := u.smalls.hp.trans
    ((Nat.le_self_pow (by decide : 800 ≠ 0) _).trans u.smalls.hk)
  have he' : freq o m ≥ 1 := by unfold freq order; omega
  have hK : x.K = o.C*k o m := by rw [hh.K,o.order_eq]; rfl
  refine ⟨by omega,by rw [hh.D]; unfold width; omega,by rw [hh.mix]; exact he',
    by rw [hh.D]; exact o.hcD,by rw [hh.mix]; exact hk,by rw [hh.freq]; omega,
    by rw [hh.mix]; exact hτ,hx,by omega,hn,?_,?_,(JointAmp.place o m).2,
    (JointGrowth.floor o u.smalls.hm).2.2.2.2.1,hpk,?_,hb,?_,hq,hh.top.symm.le,
    ?_,?_,by unfold base; omega,?_,?_,u.more.hw,JointData.ceiling o u,u.eta,u.more.hsum⟩
  · have hh' : bits s m/(2*d) ≤ bits s m/2 := Nat.div_le_div_left (by omega) (by decide)
    omega
  · linarith only [ha,hl]
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hc)).trans (hb.trans hpk)
  · exact (Nat.pow_le_pow_right (by decide) ht).trans (Nat.le_succ _)
  · have := u.smalls.tag
    omega
  · rw [hK,win]
    linarith only [(JointGrid.lengths o m).2.2,Nat.zero_le (v o m^8)]
  · rw [hK,base]
    linarith only [Nat.zero_le (fee o M*k o m),Nat.zero_le (k o m)]
  · unfold base
    linarith only [Nat.zero_le (d*o.C*k o m),Nat.zero_le (d*k o m),Nat.zero_le (k o m)]

end BPSW.JointBand

#check @BPSW.JointBand.fit
#print axioms BPSW.JointBand.fit
