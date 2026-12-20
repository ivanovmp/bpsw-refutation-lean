import BPSW.FreezeOrder

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.FreezeFloor

theorem bounds {N u v : ℕ} (hN : 2 ≤ N) (hu : 0 < u) (hv : 0 < v)
    (hl : N < u*v) (hh : u*v ≤ 2*N) :
    let t := 2*N/v
    let h := Real.log (↑(2*N:ℕ):ℝ)
    u ≤ t ∧ N < t*v ∧ t*v ≤ 2*N ∧
      h/2 ≤ Real.log (↑(u*v:ℕ):ℝ) ∧ FreezeOrder.gap (u*v) (t*v) ≤ 2/h := by
  dsimp only
  let t := 2*N/v
  let h := Real.log (↑(2*N:ℕ):ℝ)
  have hut : u ≤ t := (Nat.le_div_iff_mul_le hv).mpr hh
  have hmid : u*v ≤ t*v := Nat.mul_le_mul_right v hut
  have hlow : N < t*v := hl.trans_le hmid
  have hup : t*v ≤ 2*N := Nat.div_mul_le_self _ _
  have hpos : 0 < h := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM0 : (0:ℝ) < (↑(u*v:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hu hv)
  have hT0 : (0:ℝ) < (↑(t*v:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : h = Real.log 2 + Real.log N := by
    unfold h
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN0.ne']
  have hlogm : Real.log N ≤ Real.log (↑(u*v:ℕ):ℝ) :=
    Real.log_le_log hN0 (Nat.cast_le.mpr hl.le)
  have hlog2 : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hN)
  have hhalf : h/2 ≤ Real.log (↑(u*v:ℕ):ℝ) := by
    linarith only [hsplit, hlogm, hlog2]
  refine ⟨hut, hlow, hup, hhalf, ?_⟩
  have htlog : Real.log (↑(t*v:ℕ):ℝ) ≤ h := Real.log_le_log hT0 (Nat.cast_le.mpr hup)
  have hmtlog : Real.log (↑(u*v:ℕ):ℝ) ≤ Real.log (↑(t*v:ℕ):ℝ) :=
    Real.log_le_log hM0 (Nat.cast_le.mpr hmid)
  have hlog2_one : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans_eq (by norm_num)
  have hd : Real.log (↑(t*v:ℕ):ℝ) - Real.log (↑(u*v:ℕ):ℝ) ≤ 1 := by
    linarith only [htlog, hlogm, hsplit, hlog2_one]
  have hT_half := hhalf.trans hmtlog
  change FreezeOrder.gap (u*v) (t*v) ≤ 2/h
  calc
    _ ≤ 1 / Real.log (↑(t*v:ℕ):ℝ) :=
      div_le_div_of_nonneg_right hd ((half_pos hpos).le.trans hT_half)
    _ ≤ 1 / (h/2) := one_div_le_one_div_of_le (half_pos hpos) hT_half
    _ = _ := one_div_div h 2

end BPSW.FreezeFloor

#check @BPSW.FreezeFloor.bounds
#print axioms BPSW.FreezeFloor.bounds
