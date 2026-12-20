import BPSW.MarginScales

set_option Elab.async false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 12000

open Filter BPSW.BoxDyadic

namespace BPSW.MarkScale

theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let k := b / d
      let z : ℕ := 2 ^ (k / 1760)
      let w := SlotCut.W s m
      let h := Real.log (↑(2 * 2 ^ (b - 1) : ℕ) : ℝ)
      let L : ℕ := 2 ^ k
      1 < w ∧ w ≤ z ∧ w ^ 2 ≤ L ∧ z ≤ L ∧ z ^ 880 ≤ 2 ^ (k / 2) ∧
        h * MassClass.V z ≤ 7040 * (d : ℝ) ∧ h + SlotPrice.C w ≤ 197 * (b : ℝ) := by
  filter_upwards [MarginScales.eventual hs hd, SlotCut.lower hs 2,
    SlotCut.small hs (1760 * d), eventually_ge_atTop (3520 * d)] with m hmargin hw hsmall hm
  let b := bits s m
  let k := b / d
  let a := SlotCut.index s m
  let j := k / 1760
  let z : ℕ := 2 ^ j
  let w := SlotCut.W s m
  let h := Real.log (↑(2 * 2 ^ (b - 1) : ℕ) : ℝ)
  let L : ℕ := 2 ^ k
  change 1 < w ∧ w ≤ z ∧ w ^ 2 ≤ L ∧ z ≤ L ∧ z ^ 880 ≤ 2 ^ (k / 2) ∧
    h * MassClass.V z ≤ 7040 * (d : ℝ) ∧ h + SlotPrice.C w ≤ 197 * (b : ℝ)
  have hbk : b ≤ 2 * d * k := hmargin.2.2.2.2
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hk : 3520 ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (hm.trans hmb)
  have hb : 1 ≤ b := (show 0 < 3520*d by positivity).trans_le (hm.trans hmb)
  have hak : a * 1760 ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (calc
    _ = a * (1760 * d) := by ring
    _ ≤ m := hsmall
    _ ≤ b := hmb)
  have haj : a ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 1760)).mpr hak
  have hwa : w = 2 ^ a := rfl
  have hwz : w ≤ z := by
    rw [hwa]
    exact Nat.pow_le_pow_right (by decide) haj
  have hwL : w ^ 2 ≤ L := by
    rw [hwa, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hzL : z ≤ L := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hz880 : z ^ 880 ≤ 2 ^ (k / 2) := by
    change ((2:ℕ) ^ j) ^ 880 ≤ 2 ^ (k / 2)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_assoc, show 880 * 2 = 1760 by decide]
    exact Nat.div_mul_le_self _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hh]
  have hlog : h = (b : ℝ) * Real.log 2 := by
    dsimp only [h]
    rw [mul_comm (2:ℕ), ← pow_succ, Nat.sub_add_cancel hb,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogz : Real.log (z : ℝ) = (j : ℝ) * Real.log 2 := by
    dsimp only [z]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogw : Real.log (w : ℝ) = (a : ℝ) * Real.log 2 := by
    rw [hwa, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hw1 : 1 < w := hw
  have hz1 : 1 < z := hw1.trans_le hwz
  have hV : 0 < MassClass.V z := (SlotEuler.upper hz1).1
  have hVlog : MassClass.V z * Real.log ((z : ℝ) + 1) ≤ 1 := by
    simpa only [Nat.totient_one, Nat.cast_one, mul_one, MassClass.V] using
      (PrimeMask.bound (m := 1) hz1.le (by decide : 0 < (1:ℕ)))
  have hkj : k ≤ 3520 * j := by
    have hj : 1 ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 1760)).mpr
      (by simpa only [one_mul] using (show 1760 ≤ k from (by decide : 1760 ≤ 3520).trans hk))
    have hk' : k < (j + 1) * 1760 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 1760)).mp (Nat.lt_succ_self j)
    calc
      k ≤ (j + 1) * 1760 := hk'.le
      _ ≤ (j + j) * 1760 := Nat.mul_le_mul_right _ (Nat.add_le_add_left hj j)
      _ = 3520 * j := by ring
  have hbj : b ≤ 7040 * d * j := calc
    b ≤ 2 * d * k := hbk
    _ ≤ (2 * d) * (3520 * j) := Nat.mul_le_mul_left _ hkj
    _ = _ := by ring
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by linarith)
  have hcost : h * MassClass.V z ≤ 7040 * (d : ℝ) := calc
    _ ≤ ((7040 * (d : ℝ)) * Real.log (z : ℝ)) * MassClass.V z := by
      apply mul_le_mul_of_nonneg_right _ hV.le
      rw [hlog, hlogz, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbj) hlog2.le
    _ ≤ ((7040 * (d : ℝ)) * Real.log ((z : ℝ) + 1)) * MassClass.V z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogz_le (by positivity)) hV.le
    _ = (7040 * (d : ℝ)) * (MassClass.V z * Real.log ((z : ℝ) + 1)) := by ring
    _ ≤ 7040 * (d : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hVlog
        (show 0 ≤ 7040 * (d : ℝ) by positivity)
  have hab : a ≤ b := calc
    a ≤ k := by omega
    _ ≤ b := Nat.div_le_self _ _
  have hlogwb : Real.log (w : ℝ) ≤ (b : ℝ) := by
    rw [hlogw]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le).trans
      (Nat.cast_le.mpr hab)
  have hh : h ≤ (b : ℝ) := by
    rw [hlog]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le
  have hC : SlotPrice.C w ≤ 4 * (1 + 48 * Real.log (w : ℝ)) := (SlotEuler.upper hw1).2
  refine ⟨hw1, hwz, hwL, hzL, hz880, hcost, ?_⟩
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith only [hh, hlogwb, hC, hbR]

end BPSW.MarkScale

#check @BPSW.MarkScale.eventual
#print axioms BPSW.MarkScale.eventual
