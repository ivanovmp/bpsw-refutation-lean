import BPSW.NumberFloor

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberPop

private theorem room_power {s d m : ℕ} (p : Parameters s d) (hm : 0 < m) :
    (W s m^2 * B s m)^100 ≤ X s m^6 := by
  have hw := (initial p hm).1
  have hs := (widths p hm).1
  have hB : B s m^20 = X s m := by
    rw [B, ← pow_mul, (lengths p m).2.2.2.2.1, X]
  have hW : W s m^200 ≤ X s m := by
    rw [(powers s m).2.1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = W s m^200 * (B s m^20)^5 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ X s m * (X s m)^5 := by rw [hB]; exact Nat.mul_le_mul_right _ hW
    _ = _ := (pow_succ' _ 5).symm

theorem room {s d m : ℕ} (p : Parameters s d) (hm : 0 < m) :
    W s m^2 * B s m ≤ X s m := by
  have hx : 0 < X s m := by unfold X; positivity
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (100 : ℕ) ≠ 0)).mp
  exact (room_power p hm).trans (Nat.pow_le_pow_right hx (by decide))

/-- The lower bound for the old-pool size in the logarithmic population field. -/
theorem pop {s d R : ℕ} (p : Parameters s d) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      93 * Real.log (↑(X s m+1 : ℕ) : ℝ) ≤
        100 * Real.log ((N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8) := by
  filter_upwards [NumberFloor.sizes p hR, NumberFloor.growth p (64*R) 1,
    eventually_ge_atTop 1] with m hsize hg hm
  obtain ⟨hn, hsize, _⟩ := hsize
  obtain ⟨hw, hell, _, hWX⟩ := initial p hm
  have hW₀ : (0 : ℝ) < W s m := Nat.cast_pos.mpr (by omega)
  have hN₀ : (0 : ℝ) < N s R m := Nat.cast_pos.mpr hn
  have hB₀ : (0 : ℝ) < B s m := by unfold B; positivity
  have hx₀ : (0 : ℝ) < X s m := by unfold X; positivity
  have hx₁ : (1 : ℝ) ≤ X s m := by exact_mod_cast hw.le.trans hWX
  have hmul : 8 * (X s m : ℝ) ≤ (W s m : ℝ) * N s R m := by
    have h16 : 16*(R : ℝ)*bits s m ≤ W s m := by
      rw [pow_one] at hg
      have ht : 0 ≤ (R : ℝ)*bits s m := by positivity
      linarith only [hg, ht]
    calc
      _ ≤ 8 * (2*(R : ℝ)*bits s m*N s R m) :=
        mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ = (16*(R : ℝ)*bits s m)*N s R m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h16 hN₀.le
  let base : ℝ := (W s m : ℝ)^2 * B s m
  have hb₀ : 0 < base := by dsimp [base]; positivity
  have hcompare : (X s m : ℝ)/base ≤ (N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8 := by
    rw [show (N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8 =
        (N s R m : ℝ)/(8*(W s m : ℝ)*B s m) by ring]
    apply (div_le_div_iff₀ hb₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hmul
      (show 0 ≤ (W s m : ℝ)*B s m by positivity)
    dsimp [base]
    convert h using 1 <;> ring
  have hpow : base^100 ≤ (X s m : ℝ)^6 := by
    dsimp [base]
    exact_mod_cast room_power p hm
  have hbase := Real.log_le_log (pow_pos hb₀ _) hpow
  rw [Real.log_pow, Real.log_pow] at hbase
  have hhigh := Real.log_le_log (div_pos hx₀ hb₀) hcompare
  rw [Real.log_div hx₀.ne' hb₀.ne'] at hhigh
  have hx93 : (2 : ℝ)^93 ≤ X s m := by
    exact_mod_cast (show (2 : ℕ)^93 ≤ X s m by
      unfold X
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hlower := Real.log_le_log (show (0 : ℝ) < 2^93 by positivity) hx93
  rw [Real.log_pow] at hlower
  have hxplus : (↑(X s m+1 : ℕ) : ℝ) ≤ 2*(X s m : ℝ) := by
    push_cast
    linarith
  have hupper := Real.log_le_log (show (0 : ℝ) < (↑(X s m+1 : ℕ) : ℝ) by positivity) hxplus
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hupper
  norm_num only [Nat.cast_ofNat] at hbase hlower
  linarith only [hbase, hhigh, hlower, hupper]

end BPSW.NumberPop

#check @BPSW.NumberPop.room
#check @BPSW.NumberPop.pop
#print axioms BPSW.NumberPop.room
#print axioms BPSW.NumberPop.pop
