import BPSW.BoxDyadic

set_option Elab.async false
set_option maxHeartbeats 650000

open BPSW.BoxDyadic

namespace BPSW.MassGrid

theorem widths {s m u p L : ℕ} (hs : 100 ≤ s) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hu : 1 ≤ u) (hm : 4*p*L*u ≤ m) :
    m ≤ left s m ∧ 3*m + left s m ≤ right s m ∧
      bits s m < left s m * (4*s+1) ∧
      right s m * (2*s) + m + u + 1 ≤ bits s m ∧
      (p*u+u)*L ≤ m ∧ m + 1 ≤ bits s m := by
  have hw : (p*u+u)*L ≤ m := calc
    _ = (p+1)*u*L := by ring
    _ ≤ (4*p)*u*L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right u (show p+1 ≤ 4*p by omega))
    _ = 4*p*L*u := by ring
    _ ≤ m := hm
  have hum : u ≤ m := calc
    _ ≤ p*u+u := Nat.le_add_left _ _
    _ ≤ (p*u+u)*L := Nat.le_mul_of_pos_right _ hL
    _ ≤ m := hw
  have hmpos : 0 < m := hu.trans hum
  have hsm : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have hssm : 100 * (s*m) ≤ s*s*m := by
    rw [mul_assoc s]
    exact Nat.mul_le_mul_right _ hs
  have hleft : left s m + 9*m = 12*s*m := by
    unfold left
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hright : right s m + 3*m = 12*s*m := by
    unfold right
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hslack : right s m * (2*s) + 6*(s*m) = bits s m := by
    unfold bits
    nlinarith only [congrArg (fun x => x*s) hright]
  refine ⟨?_, ?_, ?_, ?_, hw, ?_⟩
  · linarith only [hsm, hleft]
  · linarith only [hleft, hright]
  · unfold bits
    nlinarith only [hleft, congrArg (fun x => x*s) hleft, hssm, hsm, hmpos]
  · omega
  · calc
      m + 1 ≤ 24 * (s*s*m) := by omega
      _ = bits s m := by unfold bits; ring

theorem ramp {K w p u m : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) (hu : 4*p+3 ≤ u)
    (hl : w*u ≤ m) (hh : m < w*(u+1)) :
    4*K*w*(p*u) ≤ (4*p+1)*(K*m-1) ∧
      (4*p+3)*(K*m) ≤ 4*K*w*(p*u+u) := by
  have hfloor := Nat.mul_le_mul_left K hl
  have huK : u ≤ K*(w*u) :=
    (Nat.le_mul_of_pos_left u hw).trans (Nat.le_mul_of_pos_left _ hK)
  have hKm : 1 ≤ K*m := by omega
  have hpay : 4*K*w*(p*u) + (4*p+1) ≤ (4*p+1)*(K*m) := calc
    _ ≤ 4*K*w*(p*u) + K*(w*u) := Nat.add_le_add_left (by omega) _
    _ = (4*p+1)*(K*(w*u)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hfloor
  have hsub : (4*p+1)*(K*m-1) + (4*p+1) = (4*p+1)*(K*m) := by
    simpa only [mul_add, mul_one] using congrArg (fun x => (4*p+1)*x) (Nat.sub_add_cancel hKm)
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ (4*p+3)*(K*(w*(u+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh.le)
    _ = K*w*((4*p+3)*u + (4*p+3)) := by ring
    _ ≤ K*w*((4*p+3)*u + u) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
    _ = _ := by ring

end BPSW.MassGrid

#check @BPSW.MassGrid.widths
#check @BPSW.MassGrid.ramp
#print axioms BPSW.MassGrid.widths
#print axioms BPSW.MassGrid.ramp
