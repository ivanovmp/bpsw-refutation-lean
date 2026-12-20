import BPSW.JointGrowth

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.JointPaid

/-- The paid-prime bound from a scalar shape has size at most a fixed multiple of (W^8). -/
private theorem count_le {s d r m F R M b l q : ℕ} (hm : 0 < m)
    (o : JointBase.Base s d r) {x : NumberOuter.Numbers s d r m}
    (hshape : NumberScalars.Shape F R M b l q x) :
    CutoffPaid.count x ≤ (1+4*2^s+48*s+width d)*W s m^8 := by
  have hw := (initial o.toParameters hm).1
  have hw₈ : 0 < W s m^8 := pow_pos (by omega) _
  rw [CutoffPaid.count, hshape.J, hshape.D]
  change T s m + 4*(2^s + 12*s*T s m) + width d ≤ _
  rw [(powers s m).2.2]
  calc
    _ = (1+48*s)*W s m^8+(4*2^s+width d) := by ring
    _ ≤ (1+48*s)*W s m^8+(4*2^s+width d)*W s m^8 :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw₈) _
    _ = _ := by ring

/-- The dyadic grid eventually pays for the complete paid-prime count. -/
theorem eventual {s d r : ℕ} (o : JointBase.Base s d r) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {M : ℕ} (x : NumberOuter.Numbers s d r m),
      NumberScalars.Shape (JointGrid.F o) R M (JointGrid.freq o m) (JointGrid.k o m/50)
        (2^JointGrid.Pbit o m) x → 4*(3+(bits s m+1)*CutoffPaid.count x) ≤ JointGrid.v o m := by
  let c := 1+4*2^s+48*s+width d
  filter_upwards [eventually_ge_atTop (4*(3+c)), eventually_ge_atTop 1] with m hc hm
  have hW := (JointGrowth.floor o hm).2.2.1
  let n := bits s m+1
  let w := W s m
  have hw : 0 < w := hm.trans hW
  have hlarge : 4*(3+c) ≤ w := hc.trans hW
  have h3 : 3 ≤ 3*(n*w^8) := Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos hw _))
  have hr := (JointGrid.positive o).1
  intro M x hshape
  have hcount : CutoffPaid.count x ≤ c*w^8 := count_le hm o hshape
  change 4*(3+n*CutoffPaid.count x) ≤ _
  calc
    _ ≤ 4*(3+n*(c*w^8)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _)
    _ ≤ 4*(3*(n*w^8)+n*(c*w^8)) := Nat.mul_le_mul_left _ (Nat.add_le_add h3 le_rfl)
    _ = n*((4*(3+c))*w^8) := by ring
    _ ≤ n*(w*w^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlarge)
    _ = n*w^9 := by rw [← pow_succ' w 8]
    _ ≤ n*w^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by decide))
    _ ≤ _ := by
      change n*w^100 ≤ JointGrid.mulR o*n*w^100
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n hr)

end BPSW.JointPaid

#check @BPSW.JointPaid.eventual
#print axioms BPSW.JointPaid.eventual
