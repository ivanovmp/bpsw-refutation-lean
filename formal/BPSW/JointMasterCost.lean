import BPSW.NumberCheck

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

namespace BPSW.JointMasterCost

/-- Verify the diagonal and the two remaining master gap costs on the joint scale. -/
theorem bound {b k S w v X W s r C U d L M j : ℕ}
    (hL : L = 4000*b*S) (hM : M = (C*k+1)*L) (hj : j = 16*s*M)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hS : 1 ≤ S) (_hw : 1 ≤ w) (hv : v ≤ k)
    (hX : X ≤ W^(16*s)) (hjW : j ≤ W^804) (hW : 2 ≤ W) (hr : 805 ≤ r)
    (hU : 6400000*(C+1) ≤ U)
    (hmargin : 6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000 ≤ w) :
    X^M*j^j ≤ (W^r)^j ∧
      1600*w*M ≤ (U*w)*b*k*S ∧
        6+v+2*j+2*d*j ≤ (U*w)*b*k*S := by
  have hMbound : M ≤ (C+1)*4000*(b*k*S) := by
    calc
      _ = (C*k+1)*(4000*b*S) := by rw [hM, hL]
      _ ≤ ((C+1)*k)*(4000*b*S) := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hk _
      _ = _ := by ring
  have hjbound : j ≤ (16*s*(C+1)*4000)*(b*k*S) := by
    calc
      _ = 16*s*M := hj
      _ ≤ (16*s)*((C+1)*4000*(b*k*S)) := Nat.mul_le_mul_left _ hMbound
      _ = _ := by ring
  have hmin : 1 ≤ b*k*S := Nat.mul_pos (Nat.mul_pos hb hk) hS
  have hvbound : v ≤ b*k*S := hv.trans (by
    simpa only [one_mul, mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right k hb) hS)
  have hU₁ : 1 ≤ U := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (W^(16*s))^M*(W^804)^j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hX _) (Nat.pow_le_pow_left hjW _)
      _ = W^(805*j) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← hj]
        congr 1
        omega
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hr)
  · calc
      _ ≤ (1600*w)*((C+1)*4000*(b*k*S)) := Nat.mul_le_mul_left _ hMbound
      _ = (6400000*(C+1))*w*(b*k*S) := by ring
      _ ≤ (U*w)*(b*k*S) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU)
      _ = _ := by ring
  · calc
      _ ≤ 6*(b*k*S) + (b*k*S) + 2*((16*s*(C+1)*4000)*(b*k*S)) +
          (2*d)*((16*s*(C+1)*4000)*(b*k*S)) :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left 6 hmin)
            hvbound) (Nat.mul_le_mul_left _ hjbound)) (Nat.mul_le_mul_left _ hjbound)
      _ = (6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000)*(b*k*S) := by ring
      _ ≤ w*(b*k*S) := Nat.mul_le_mul_right _ hmargin
      _ ≤ (U*w)*(b*k*S) := by
        apply Nat.mul_le_mul_right
        simpa only [one_mul] using Nat.mul_le_mul_right w hU₁
      _ = _ := by ring

end BPSW.JointMasterCost

#check @BPSW.JointMasterCost.bound
#print axioms BPSW.JointMasterCost.bound
