import BPSW.NumberTests

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointBase

structure Base (s d r : ℕ) extends Good s d r where
  c : ℕ
  U : ℕ
  H : ℕ
  P : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  order_eq : C = amount d
  hC : 0 < C
  hc : 0 < c
  hcD : 100000000*d*width d ≤ c
  hU : 6400000*(C+1) ≤ U
  hH : H = 4*C*U
  hP : 1000 ≤ P
  hP' : 10000*c*H ≤ P
  hU' : U+804 ≤ 64*P
  hA : 0 < A
  hB : 0 < B
  high : 384*4410000*H*A ≤ 8*s
  slots : P*A = 500*c*s
  master : 36*s ≤ B*U*A
  upper : 1000*P ≤ 8*s
  large : 7000*P ≤ r

variable {s d r : ℕ}

theorem enough (h : ∀ s d r : ℕ, Base s d r → NumberTests.Compatible s d r) :
    NumberTests.Budget := by
  filter_upwards [eventually_ge_atTop 100000] with d hd
  let C := amount d
  let c := 100000000*d*width d
  let U := 100000000*(C+1)
  let H := 4*C*U
  let P := 1000000000*4410000*c*H
  let B := 10000000000*4410000*C
  let r := 256000*P+800
  have hd' : 0 < d := by omega
  have hD : 0 < width d := by unfold width; omega
  have hC : 0 < C := by unfold C amount NumberRisk.amp; positivity
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < U := by unfold U; positivity
  have hh : 0 < H := by unfold H; positivity
  have he : 1000 ≤ P := by
    have := Nat.mul_pos hc hh
    unfold P
    linarith
  refine ⟨r,by unfold r; omega,frequently_atTop.mpr ?_⟩
  intro n
  let S := 40000*d*(2*d*(r+10)+n+1)
  let s := P*S
  let A := 500*c*S
  have hS : 2*d*(r+10)+n+1 ≤ S :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hs : S ≤ s := Nat.le_mul_of_pos_left _ (by omega)
  have hmargin : 2*d*(r+10) ≤ s :=
    (Nat.le_add_right _ n).trans ((Nat.le_succ _).trans (hS.trans hs))
  have hp : Good s d r := by
    have hl : 2*d ≤ 2*d*(r+10) := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨⟨hd,hl.trans hmargin,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _⟩,by unfold r; omega,hmargin⟩
  refine ⟨s,(Nat.le_add_left _ _).trans ((Nat.le_succ _).trans (hS.trans hs)),hp,h s d r ⟨hp,c,U,H,P,A,B,C,rfl,hC,hc,le_rfl,?_,rfl,he,
    ?_,?_,by unfold A; positivity,by unfold B; positivity,?_,?_,?_,?_,?_⟩⟩
  · unfold U; omega
  · unfold P
    linarith only [Nat.zero_le (c*H)]
  · have hl : U ≤ c*C*U := Nat.le_mul_of_pos_left _ (by positivity)
    have hm : 1 ≤ U := hu
    unfold P H
    linarith only [hl,hm]
  · unfold A s P
    linarith only [Nat.zero_le (c*H*S)]
  · unfold A s; ring
  · unfold s P H B A
    linarith only [Nat.zero_le (c*C*U*S)]
  · unfold s
    have h' : 1000 ≤ 8*S := by
      have := Nat.le_mul_of_pos_right (2*d) (by omega : 0 < r+10)
      omega
    linarith only [Nat.mul_le_mul_left P h']
  · unfold r; omega

end BPSW.JointBase

#check @BPSW.JointBase.enough
#print axioms BPSW.JointBase.enough
