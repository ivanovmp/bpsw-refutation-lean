import BPSW.JointBase

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointGrid

open BPSW.JointBase
variable {s d r m : ℕ} (o : Base s d r)

def mulR := (64*4410000)*(20000000*o.c)*50*(24*s)
def F := o.A*mulR o^8
def amb := o.C*o.A
def v (m : ℕ) := mulR o*(bits s m+1)*W s m^100
def k (m : ℕ) := NumberSample.size s (F o) m
def rho (m : ℕ) := (v o m)^8/(64*4410000)
def E (m : ℕ) := k o m/(20000000*o.c)
def order (m : ℕ) := 20000*E o m
def freq (m : ℕ) := 1000*order o m-1
def slope (m : ℕ) := o.H*k o m/(24*s)
def Pbit (m : ℕ) := o.P * step s m
def Hbit (m : ℕ) := o.H * step s m
def Ubit (m : ℕ) := o.U * step s m
def win (m : ℕ) := (8+2*amb o)*v o m^8
def tower (m : ℕ) := (bits s m+1)^(24*s)
def idx (m : ℕ) := 16*s*((o.C*k o m+1)*(4000*o.B*tower (s := s) m))

theorem positive : 0 < mulR o ∧ 0 < F o ∧ 0 < o.H ∧ 0 < o.U := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  have hc := o.hc
  have ha := o.hA
  have hu : 0 < o.U := by have := o.hU; omega
  have := o.hC
  rw [o.hH]
  unfold F mulR
  exact ⟨by positivity,by positivity,by positivity,hu⟩

theorem exacts (m : ℕ) :
    v o m^8 = 64*4410000*rho o m ∧ k o m = 20000000*o.c*E o m ∧
    24*s*slope o m = o.H*k o m := by
  have hd : mulR o ∣ k o m := by
    unfold k NumberSample.size F
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _
  have hv : 64*4410000 ∣ v o m := by
    unfold v mulR
    repeat' first | exact dvd_rfl | apply dvd_mul_of_dvd_left
  have he : 20000000*o.c ∣ mulR o := by
    unfold mulR
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hs : 24*s ∣ mulR o := dvd_mul_left _ _
  exact ⟨(Nat.mul_div_cancel' (hv.trans (dvd_pow_self _ (by decide)))).symm,
    (Nat.mul_div_cancel' (he.trans hd)).symm,
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hs.trans hd) _)⟩

theorem lengths (m : ℕ) :
    k o m*(bits s m+1) = o.A*v o m^8 ∧
    k o m = o.A*mulR o*W s m^100*v o m^7 ∧
    o.C*k o m*(bits s m+1) = amb o*v o m^8 := by
  unfold k NumberSample.size F v amb
  constructor
  · ring
  constructor <;> ring

theorem weights (hm : 0 < m) :
    0 < k o m ∧ 0 < E o m ∧ 0 < rho o m ∧
    k o m = o.c*(freq o m+1) ∧ freq o m = 2*(500*order o m-1)+1 ∧
    10000000*(E o m+1) ≤ freq o m+1 := by
  obtain ⟨hr,hf,_,_⟩ := positive o
  have hw := (initial o.toParameters hm).1
  have hv : 0 < v o m := by unfold v; positivity
  have hk : 0 < k o m := by unfold k NumberSample.size; positivity
  obtain ⟨hv',hk',_⟩ := exacts o m
  have he := Nat.pos_of_mul_pos_left (hk.trans_eq hk')
  have hp := Nat.pos_of_mul_pos_left ((pow_pos hv 8).trans_eq hv')
  refine ⟨hk,he,hp,?_,?_,?_⟩
  · rw [freq,order,Nat.sub_add_cancel (by omega)]
    linarith only [hk']
  · unfold freq order; omega
  · unfold freq order; omega

end BPSW.JointGrid

#check @BPSW.JointGrid.positive
#check @BPSW.JointGrid.exacts
#check @BPSW.JointGrid.lengths
#check @BPSW.JointGrid.weights
#print axioms BPSW.JointGrid.positive
#print axioms BPSW.JointGrid.exacts
#print axioms BPSW.JointGrid.lengths
#print axioms BPSW.JointGrid.weights
