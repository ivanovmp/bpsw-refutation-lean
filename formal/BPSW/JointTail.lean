import BPSW.JointGrowth
import BPSW.JointRate

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointTail

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointGrowth

def rest (s d C : ℕ) := 6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000

structure Basic (o : Base s d r) (m : ℕ) : Prop where
  hm : 1 ≤ m
  hw : 10 ≤ W s m
  hv : 4 ≤ v o m
  hrest : rest s d o.C ≤ step s m
  hn : bits s m + 1 ≤ W s m
  hp : Pbit o m ≤ W s m
  hk : W s m^800 ≤ k o m
  hbig : k o m ≤ W s m^801
  hv' : v o m ≤ W s m^101
  tag : win o m+Hbit o m*k o m+(bits s m+1)+v o m^8 ≤ W s m^1000
  idx : 1+v o m+amb o*v o m^8+2*SieveDyadic.bits (v o m) ≤ W s m^1000
  rate : 4000*o.B*tower (s := s) m ≤ W s m
  diagonal : JointGrid.idx o m ≤ W s m^804
  small : 12*(4*o.B*k o m)*tower (s := s) m ≤ W s m^804

theorem basic : ∀ᶠ m : ℕ in atTop, Basic o m := by
  filter_upwards [eventually_ge_atTop 10,eventually_ge_atTop (rest s d o.C),
    eventually_ge_atTop (amb o),eventually_ge_atTop (16*s*(o.C+1)),
    poly o 1 1,poly o o.P 1,poly o (mulR o) 1,poly o (4000*o.B) (24*s),
    NumberSample.growth o.toParameters (positive o).2.1 1] with
    m hm hr hl hj hn hp hv ht hk
  obtain ⟨hstep,he,hw,hwv,hvk,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  rw [pow_one,one_mul] at hn
  rw [pow_one] at hp hv
  have hp' : Pbit o m ≤ W s m :=
    (Nat.mul_le_mul_left o.P (he.trans (Nat.le_succ _))).trans hp
  have hv' : v o m ≤ W s m^101 := by
    rw [v,pow_succ' _ 100]
    exact Nat.mul_le_mul_right _ hv
  have hh : Hbit o m ≤ W s m := by
    have := (JointHeight.bounds o (show 0 < m by omega)).2.2.2.2.1
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) o.hc)).trans
      (this.trans hp')
  have he' := JointRate.tag (hm.trans hw) hv' hk.2.1 hh hn (hl.trans hw)
  have hc := JointRate.master (show 1 ≤ W s m by omega) hk.2.1 ht (hj.trans hw)
  exact ⟨by omega,hm.trans hw,by omega,hr.trans hstep,hn,hp',hk.1,hk.2.1,hv',
    he'.1,he'.2,ht,hc.1,hc.2⟩

structure Further (o : Base s d r) (m : ℕ) : Prop where
  hv : v o m^30 ≤ 2^v o m
  hK : amb o ≤ v o m
  hw : win o m+1 ≤ 2^v o m
  hr : win o m+1 ≤ 2^rho o m
  hB : 4*(4*4410000)+2 ≤ rho o m
  hsum : 100*k o m ≤ 2^k o m
  hρ : 2*(o.C+1)*k o m ≤ rho o m
  hsize : 2*v o m+2 ≤ k o m

theorem further : ∀ᶠ m : ℕ in atTop, Further o m := by
  obtain ⟨hv,hk,hr⟩ := grows o
  filter_upwards [hv.eventually (far 1 30),hv.eventually (eventually_ge_atTop (amb o)),
    hv.eventually (far (8+2*amb o+1) 8),
    hr.eventually (far ((8+2*amb o)*(64*4410000)+1) 1),
    hr.eventually (eventually_ge_atTop (4*(4*4410000)+2)),hk.eventually (far 100 1),
    lower o (2*(o.C+1)),basic o] with m hv' hA h1 h2 h3 h4 h5 h
  rw [one_mul] at hv'
  rw [pow_one] at h2 h4
  have he := h.hv
  have ht := (JointGrowth.floor o h.hm).2.2.2.2.2
  have hu := (weights o h.hm).2.2.2.1
  have ho : freq o m+1 ≤ k o m := by
    exact (Nat.le_mul_of_pos_left _ o.hc).trans_eq hu.symm
  refine ⟨hv',hA,?_,?_,h3,h4,h5,?_⟩
  · rw [win]
    linarith only [h1,Nat.one_le_pow 8 (v o m) (by omega)]
  · rw [win,(exacts o m).1]
    linarith only [h2,h3]
  · have := Nat.le_self_pow (by decide : 7 ≠ 0) (v o m)
    unfold freq at ho
    omega

end BPSW.JointTail

#check @BPSW.JointTail.basic
#check @BPSW.JointTail.further
#print axioms BPSW.JointTail.basic
#print axioms BPSW.JointTail.further
