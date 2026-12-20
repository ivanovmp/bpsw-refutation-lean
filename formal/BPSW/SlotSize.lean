import BPSW.SlotPrice

set_option Elab.async false
set_option maxHeartbeats 650000

open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.SlotSize

private theorem dyadic {s m : ℕ} (hs : 100 ≤ s) (hm : 1 ≤ m) :
    (2:ℕ)^m ≤ 2^left s m ∧ 2^m ≤ N s m ∧ D s m * 2^m * 2^m ≤ N s m := by
  have ha : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have hl : left s m + 9*m = 12*s*m := by
    unfold left
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hr : right s m + 3*m = 12*s*m := by
    unfold right
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hslack : right s m * (2*s) + 6*(s*m) = bits s m := by
    unfold bits
    nlinarith only [congrArg (fun x => x*s) hr]
  have hroom : right s m * (2*s) + m + m ≤ bits s m-1 := by omega
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by linarith only [ha, hl]), ?_, ?_⟩
  · unfold N
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [D, N, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hroom

theorem eventual {s : ℕ} (hs : 100 ≤ s) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 2^m ≤ 2^left s m ∧ 2 ≤ N s m ∧
      Real.log (↑(2*N s m:ℕ):ℝ) ≤ (1+δ)*Real.log (N s m) ∧
      (23040:ℝ)*D s m*(2:ℝ)^m ≤ δ*N s m := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈(23040:ℝ)/δ⌉₊)] with m hm
  obtain ⟨hm1, hmceil⟩ := max_le_iff.mp hm
  obtain ⟨hl, hmN, hprod⟩ := dyadic hs hm1
  have hN : 2 ≤ N s m := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm1).trans hmN
  have hlarge : (23040:ℝ)/δ ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hmceil)
  have hpay : (23040:ℝ) ≤ δ*m := by
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hlarge
  refine ⟨hl, hN, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity : 0 < (↑(2^m:ℕ):ℝ)) (Nat.cast_le.mpr hmN)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hpos : (0:ℝ) < N s m := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hpos.ne']
    have hone : (1:ℝ) ≤ δ*m := (by norm_num : (1:ℝ) ≤ 23040).trans hpay
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hone hlog2,
      mul_le_mul_of_nonneg_left hlog hd.le]
  · have hpow : (m:ℝ) ≤ (2:ℝ)^m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hprod' : (D s m:ℝ)*(2:ℝ)^m*(2:ℝ)^m ≤ (N s m:ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le.mpr hprod : (↑(D s m*2^m*2^m:ℕ):ℝ) ≤ (N s m:ℝ))
    calc
      _ = (23040:ℝ)*((D s m:ℝ)*(2:ℝ)^m) := by ring
      _ ≤ (δ*(2:ℝ)^m)*((D s m:ℝ)*(2:ℝ)^m) :=
        mul_le_mul_of_nonneg_right (hpay.trans (mul_le_mul_of_nonneg_left hpow hd.le))
          (by positivity)
      _ = δ*((D s m:ℝ)*(2:ℝ)^m*(2:ℝ)^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod' hd.le

end BPSW.SlotSize

#check @BPSW.SlotSize.eventual
#print axioms BPSW.SlotSize.eventual
