import BPSW.JointData
import BPSW.JointMasterCost

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open BPSW.JointBase BPSW.JointGrid BPSW.JointData BPSW.JointItem
open BPSW.NumberOuter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.JointCheck

/-- Assemble the master check at the joint dyadic parameters. -/
theorem build {s d r m R M : ℕ} (o : Base s d r) {x : Numbers s d r m}
    (u : Ready o R M x) {i e z : ℕ} (h : Entry o m i e) (a : CleanScale.Plan x (v o m) z)
    (ht : a.t = 2^Ubit o m) (he : a.e = 3*(x.t : ℝ)/(x.qmax : ℝ)^64)
    (hζ : a.ζ = 1/(x.qmax : ℝ)^128)
    (hq : a.quota = (↑(2^(v o m^8-i*order o m) : ℕ) : ℝ)) (hak : a.k = slope o m) :
    Nonempty (CleanMaster.Check a) := by
  let k₀ := k o m
  let S := tower (s := s) m
  let L := 4000*o.B*S
  let j := idx o m
  let α := 1600*step s m
  have hm : 0 < m := u.smalls.hm
  have hW : 2 ≤ W s m := (by decide : 2 ≤ 10).trans u.smalls.hw
  have hW₀ : 0 < W s m := by omega
  have hW₁ : (1 : ℝ) ≤ W s m := by exact_mod_cast (show 1 ≤ W s m by omega)
  have hr : 1000 ≤ r := by have := o.hP; have := o.large; omega
  have hk : 0 < k₀ := (weights o hm).1
  have hS : 0 < S := pow_pos (Nat.succ_pos (bits s m)) _
  have hxK : x.K = o.C*k₀ := by
    rw [u.shape.K, o.order_eq]
    rfl
  have hX₀ : 2 ≤ X s m := hW.trans (initial o.toParameters hm).2.2.2
  have hXX : X s m+1 ≤ (X s m)^2 := by
    calc
      _ ≤ X s m+X s m := by omega
      _ = 2*X s m := by ring
      _ ≤ X s m*X s m := Nat.mul_le_mul_right _ hX₀
      _ = _ := (pow_two _).symm
  have hX16 : X s m+1 ≤ W s m^(16*s) := hXX.trans_eq (by
    rw [(powers s m).2.1, ← pow_mul]
    congr 1
    ring)
  have hZpow : (Z s d m)^d = X s m := by
    rw [Z, ← pow_mul, (BoxDyadic.lengths o.toParameters m).2.2.1, X]
  have hpowers : (X s m+1)^j ≤ Z s d m^(2*d*j) := by
    calc
      _ ≤ ((X s m)^2)^j := Nat.pow_le_pow_left hXX _
      _ = _ := by
        rw [← hZpow, ← pow_mul, ← pow_mul]
        congr 1
        ring
  have hWα : (2 : ℕ)^α = W s m^1600 := by
    dsimp [α]
    rw [W, ← pow_mul]
    congr 1
    ring
  have hAmp : x.a*(2*x.G+1)*(L : ℝ) ≤ (↑(2^α : ℕ) : ℝ) := by
    rw [hWα, Nat.cast_pow]
    calc
      _ ≤ (W s m : ℝ)^804*(W s m : ℝ) :=
        mul_le_mul u.amp (Nat.cast_le.mpr u.smalls.rate) (Nat.cast_nonneg _) (by positivity)
      _ = (W s m : ℝ)^805 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hW₁ (by decide)
  have hslot : freq o m+1 ≤ k₀ :=
    (Nat.le_mul_of_pos_left _ o.hc).trans_eq (weights o hm).2.2.2.1.symm
  have horder : order o m ≤ k₀ := by
    have hh := (JointGrowth.floor o hm).2.2.2.2.2
    exact (show order o m ≤ freq o m+1 by unfold freq; omega).trans hslot
  have hmaster := JointMasterCost.bound
    (L := L) (M := (o.C*k₀+1)*L) (j := j) rfl rfl rfl
    o.hB hk hS (JointHeight.bounds o hm).1 (JointGrowth.floor o hm).2.2.2.2.1
    hX16 u.smalls.diagonal hW (show 805 ≤ r by omega) o.hU u.smalls.hrest
  have hsmall : 12*a.t*(4*o.B*k₀)*S ≤ x.qmax^64 := by
    rw [ht, u.shape.top]
    calc
      _ = (2:ℕ)^Ubit o m * (12*(4*o.B*k₀)*S) := by ring
      _ ≤ (2:ℕ)^Ubit o m * W s m^804 := Nat.mul_le_mul_left _ u.smalls.small
      _ = (2:ℕ)^(Ubit o m+step s m*804) := by rw [W, ← pow_mul, ← pow_add]
      _ ≤ _ := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have hh := Nat.mul_le_mul_right (step s m) o.hU'
        unfold Ubit Pbit
        linarith only [hh]
  have hlowAmp : (bits s m+1)^k₀ ≤ L^a.k := by
    have hH := (JointGrid.positive o).2.2.1
    calc
      _ ≤ (bits s m+1)^(o.H*k₀) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_left _ hH)
      _ = S^slope o m := by rw [← (exacts o m).2.2]; dsimp [S, tower]; rw [pow_mul]
      _ ≤ _ := by
        rw [hak]
        exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) o.hB)) _
  have htime : 100*k₀ ≤ x.t := by
    rw [u.shape.t]
    calc
      _ ≤ W s m^2*W s m^801 := Nat.mul_le_mul
        (show 100 ≤ W s m^2 from Nat.pow_le_pow_left u.smalls.hw 2) u.smalls.hbig
      _ = W s m^803 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hW₀ (by omega)
  apply NumberCheck.build (b := o.B) (k := k₀) (s := S) (j := j) (u := 2*d*j)
    (α := α) (τ := Ubit o m) (i := i) (t := order o m) (C := o.C) (H₂ := bits s m+1)
  exact {
    target_eq := u.shape.target.trans (congrArg (fun q : ℕ => (q : ℝ)) u.shape.t).symm
    step_eq := ht
    error_eq := he
    zeta_eq := hζ
    quota_eq := hq
    order_eq := hxK
    order_pos := by rw [hxK]; exact Nat.mul_pos o.hC hk
    b_pos := o.hB
    s_pos := hS
    amplification := hAmp
    amplification_le := by rw [hWα]; exact (JointData.bounds o u).2.2.2.1
    power := hpowers
    diagonal := by rw [hxK, u.shape.t]; exact hmaster.1
    ceiling := JointData.ceiling o u
    gap_height := JointHeight.master o hm u.smalls.hv
    gap_amplification := by
      rw [hxK]
      exact hmaster.2.1
    gap_rest := hmaster.2.2
    lower_height := (Nat.le_succ _).trans ((JointGrowth.floor o hm).2.2.2.2.2.trans horder)
    lower_time := horder
    lower_base := h.lower
    lower_amplification := hlowAmp
    small := hsmall
    width_pos := by rw [u.shape.D]; unfold width; omega
    room_time := htime
    room_slots := by rw [u.shape.mix]; exact hslot
    room_trim := by rw [u.shape.freq]; exact Nat.div_le_self _ _
    room_degree := by
      rw [u.shape.degree_eq, u.shape.D, u.shape.t, NumberRisk.degree, NumberRisk.divisor]
      exact Nat.div_mul_le_self _ _
    room_qmax := by
      rw [u.shape.top]
      exact (hW.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) _)).trans (JointData.bounds o u).2.1
  }

end BPSW.JointCheck

#check @BPSW.JointCheck.build
#print axioms BPSW.JointCheck.build
