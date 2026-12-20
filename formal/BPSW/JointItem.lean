import BPSW.JointGrowth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointItem

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointGrowth BPSW.CutoffMenu

def cutoff := 2000*o.C*o.c
def fee (M : ℕ) := 10000000*o.c*M
def base (M : ℕ) := 10000*d*(o.C+1)+100*fee o M+1
def threshold (M : ℕ) := 5+2000*o.c*(1+2*base o M+o.C)+
    1000*o.c*(3*base o M+o.C+fee o M+4)

structure Entry (o : Base s d r) (m i e : ℕ) : Prop where
  hp : i < Pbit o m
  large : (i+1)*k o m ≤ rho o m
  lower : 2^(4*o.B+2*o.C+i+7) ≤ bits s m+1
  he : e ≤ W s m
  hb : e^(4*4410000) ≤ W s m
  hA : 60*e ≤ W s m

theorem entries {J : ℕ} (u : Menu J) :
    ∀ᶠ m : ℕ in atTop, ∀ i, Entry o m (u.n i) (u.E i) := by
  rw [Filter.eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop (u.n i+1),lower o (u.n i+1),
    eventually_ge_atTop (2^(4*o.B+2*o.C+u.n i+7)),
    eventually_ge_atTop (u.E i^(4*4410000)),eventually_ge_atTop (60*u.E i)]
    with m hm h1 h2 h3 h4
  obtain ⟨hl,hh,hw,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  have he : step s m ≤ Pbit o m :=
    Nat.le_mul_of_pos_left _ (by have := o.hP; omega)
  exact ⟨by omega,h1,by omega,by omega,h3.trans hw,h4.trans hw⟩

theorem rate {M i : ℕ} (_hm : 0 < m) (hi : threshold o M ≤ i)
    (hv : 2*v o m+2 ≤ k o m) :
    5 ≤ i ∧ 2*(o.C*k o m) ≤ cutoff o*order o m ∧
    2*v o m+2*(base o M*k o m)+o.C*k o m+2 ≤ i*order o m/2 ∧
    3*(base o M*k o m)+o.C*k o m+fee o M*k o m+4*k o m ≤ i*order o m := by
  have he : k o m = 1000*o.c*order o m := by
    unfold order
    linarith only [(exacts o m).2.1]
  unfold threshold at hi
  refine ⟨by omega,?_,?_,?_⟩
  · unfold cutoff
    rw [he]; exact le_of_eq (by ring)
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have ht : 2000*o.c*(1+2*base o M+o.C) ≤ i := by omega
    have hu := Nat.mul_le_mul_right (order o m) ht
    have hh := congrArg (fun q => (1+2*base o M+o.C)*q) he
    linarith only [hv,hu,hh]
  · have ht : 1000*o.c*(3*base o M+o.C+fee o M+4) ≤ i := by omega
    have hu := Nat.mul_le_mul_right (order o m) ht
    have hh := congrArg (fun q => (3*base o M+o.C+fee o M+4)*q) he
    linarith only [hu,hh]

end BPSW.JointItem

#check @BPSW.JointItem.entries
#check @BPSW.JointItem.rate
#print axioms BPSW.JointItem.entries
#print axioms BPSW.JointItem.rate
