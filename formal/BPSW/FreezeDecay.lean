import BPSW.SlotCut

set_option Elab.async false
set_option maxHeartbeats 650000

open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.FreezeDecay

theorem decay {s : ℕ} (hs : 100 ≤ s) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      A * (6 + SlotPrice.C (SlotCut.W s m)) /
        Real.log (↑(2*N s m:ℕ):ℝ) ≤ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℕ := ⌈384*A/δ⌉₊
  let M : ℕ := ⌈20*A/(δ*Real.log 2)⌉₊
  have hL : 384*A ≤ δ*(L:ℝ) := by
    simpa only [L, mul_comm] using (div_le_iff₀ hd).mp (Nat.le_ceil (384*A/δ))
  filter_upwards [SlotCut.lower hs 2, SlotCut.small hs L, eventually_ge_atTop (max 1 M)]
    with m hw hidx hm
  obtain ⟨hm1, hmM⟩ := max_le_iff.mp hm
  have hMC : 20*A ≤ (m:ℝ)*(δ*Real.log 2) :=
    (div_le_iff₀ (mul_pos hd hlog2)).mp
      ((Nat.le_ceil (20*A/(δ*Real.log 2))).trans (Nat.cast_le.mpr hmM))
  have hs0 : 0 < s := by omega
  have hbits : m ≤ bits s m := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hbitsPos : 1 ≤ bits s m := hm1.trans hbits
  have hN : 2*N s m = 2^(bits s m) := by
    rw [N, mul_comm, ← pow_succ, Nat.sub_add_cancel hbitsPos]
  have hLogN : Real.log (↑(2*N s m:ℕ):ℝ) = (bits s m:ℝ)*Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hden : 0 < Real.log (↑(2*N s m:ℕ):ℝ) := by
    rw [hLogN]
    exact mul_pos (Nat.cast_pos.mpr hbitsPos) hlog2
  have hCW : SlotPrice.C (SlotCut.W s m) ≤ 4*(1 + 48*((SlotCut.index s m:ℝ)*Real.log 2)) := by
    have hu := (SlotEuler.upper (w := SlotCut.W s m) hw).2
    rw [SlotCut.W, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hu
    exact hu
  have hidx' : (SlotCut.index s m:ℝ)*(L:ℝ) ≤ (m:ℝ) := by exact_mod_cast hidx
  have hscaled : 384*A*(SlotCut.index s m:ℝ) ≤ δ*(m:ℝ) := calc
    _ ≤ (δ*(L:ℝ))*(SlotCut.index s m:ℝ) :=
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
    _ = δ*((SlotCut.index s m:ℝ)*(L:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hidx' hd.le
  apply (div_le_iff₀ hden).mpr
  rw [hLogN]
  have hden' : (m:ℝ)*Real.log 2 ≤ (bits s m:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbits) hlog2.le
  nlinarith only [mul_le_mul_of_nonneg_left hCW hA, hMC,
    mul_le_mul_of_nonneg_right hscaled hlog2.le, mul_le_mul_of_nonneg_left hden' hd.le]

end BPSW.FreezeDecay

#check @BPSW.FreezeDecay.decay
#print axioms BPSW.FreezeDecay.decay
