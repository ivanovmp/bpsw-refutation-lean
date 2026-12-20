import BPSW.SlotPrice
import BPSW.ShiftTriangle
import BPSW.TerminalHarmonic

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.MassConvolution BPSW.PrimeMask BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarginSieve

private theorem base_zero (Y : ℕ) : PrimeSift.base 0 Y 1 0 = Finset.Icc 1 Y := by
  ext u
  simp [PrimeSift.base, Nat.ModEq, Nat.mod_one, Nat.succ_le_iff]

private theorem mask_one (w : ℕ) : mask 1 w = MassRough.small w := by
  ext p
  simp only [PrimeMask.mask, MassRough.small, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hd => h.2.ne_one (Nat.dvd_one.mp hd)⟩⟩

private theorem count_upper (w Y : ℕ) (hw : 1 ≤ w) :
    (∑ u ∈ Finset.Icc 1 Y, U w u 1) ≤ (Y:ℝ)*(2*MassClass.V w) + (w:ℝ)^440 := by
  have hbase : PrimeSift.scale 0 Y 1 = (Y:ℝ) := by simp [PrimeSift.scale]
  have hscale : 0 ≤ PrimeSift.scale 0 Y 1 := by rw [hbase]; positivity
  obtain ⟨s, hs, herr⟩ := ShortSieve.uniform w hw (mask 1 w) (prime 1 w)
    (fun _ hp => (PrimeMask.mem.mp hp).2.1) 218 ⟨109, rfl⟩ inv (fun _ hp => limits hp)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hg (q : ℕ) (hq : q ∈ mask 1 w) : 0 ≤ inv q ∧ inv q ≤ 1 :=
    ⟨(limits hq).1, (limits hq).2.1.trans (by norm_num)⟩
  have hV : 0 ≤ MassClass.V w := by
    unfold MassClass.V ShortPair.model
    exact Finset.prod_nonneg fun q hq => sub_nonneg.mpr (hg q hq).2
  have hDiv : MassClass.V w / (1-ShortTail.fee 218) ≤ 2*MassClass.V w := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hV]
  have hmain := (ShortSieve.estimate s hs herr (by linarith only [he]) hg hscale
    (PrimeSift.base 0 Y 1 0) (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors).2
  have hErr : ShortSieve.err s.U
      (ShortCount.price (PrimeSift.base 0 Y 1 0) (fun _ => 1) Nat.primeFactors)
      inv (PrimeSift.scale 0 Y 1) ≤ (w:ℝ)^440 := by
    simpa only [Nat.cast_pow, show 2*218+4 = 440 by decide] using
      (PrimeSift.error (A := 0) (B := Y) 0 s (Nat.zero_le Y) (by decide : 0 < 1))
  have hcount : ShortCount.count (PrimeSift.base 0 Y 1 0)
      (fun _ => 1) Nat.primeFactors (mask 1 w) = ∑ u ∈ Finset.Icc 1 Y, U w u 1 := by
    simp only [base_zero, mask_one, ShortCount.count, U]
  have hb := hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hDiv hscale) hErr)
  simpa only [hcount, hbase] using hb

private theorem delta_le (w u : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |ShiftTriangle.delta w c u| ≤ P w u + U w u c := by
  have hp : 0 ≤ P w u := by
    unfold P
    split
    · next hu => exact Real.log_nonneg (by exact_mod_cast hu.1.one_le)
    · exact le_rfl
  have hU : 0 ≤ U w u c := by unfold U; split <;> first | exact hc | exact le_rfl
  change |P w u - U w u c| ≤ _
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hp, abs_neg, abs_of_nonneg hU])

theorem mass {w Y : ℕ} (hw : 196 ≤ w) (hY : w^442 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 Y, (P w u + U w u (SlotPrice.C w)) ≤ 9*(Y:ℝ) := by
  let c := SlotPrice.C w
  have hw' : 1 < w := by omega
  obtain ⟨hV, hEuler⟩ := SlotEuler.upper hw'
  have hc : 0 ≤ c := div_nonneg zero_le_one hV.le
  have hcancel : c * MassClass.V w = 1 := div_mul_cancel₀ _ hV.ne'
  have hwR : (196:ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0:ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos hw0
  have hLinear : c ≤ 196*(w:ℝ) := hEuler.trans (by linarith only [hlog, hwR])
  have hsquare : c ≤ (w:ℝ)^2 := hLinear.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hwR hw0.le)
  have hcut : c*(w:ℝ)^440 ≤ (Y:ℝ) := calc
    _ ≤ (w:ℝ)^2*(w:ℝ)^440 := mul_le_mul_of_nonneg_right hsquare (by positivity)
    _ = (w:ℝ)^442 := (pow_add (w:ℝ) 2 440).symm
    _ ≤ _ := by exact_mod_cast hY
  have hU : (∑ u ∈ Finset.Icc 1 Y, U w u c) ≤ 3*(Y:ℝ) := calc
    _ = c * (∑ u ∈ Finset.Icc 1 Y, U w u 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by unfold U; split <;> simp
    _ ≤ c * ((Y:ℝ)*(2*MassClass.V w) + (w:ℝ)^440) :=
      mul_le_mul_of_nonneg_left (count_upper w Y (by omega)) hc
    _ = 2*(Y:ℝ) + c*(w:ℝ)^440 := by
      have he : c*((Y:ℝ)*(2*MassClass.V w)) = 2*(Y:ℝ) := by
        calc
          _ = (c*MassClass.V w)*(2*(Y:ℝ)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      rw [mul_add, he]
    _ ≤ _ := by linarith only [hcut]
  calc
    _ = (∑ u ∈ Finset.Icc 1 Y, P w u) + ∑ u ∈ Finset.Icc 1 Y, U w u c :=
      Finset.sum_add_distrib
    _ ≤ 6*(Y:ℝ) + 3*(Y:ℝ) := add_le_add (TerminalHarmonic.raw w Y) hU
    _ = _ := by ring

theorem bound {w Y : ℕ} (hw : 196 ≤ w) (hY : w^442 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 Y, |ShiftTriangle.delta w (SlotPrice.C w) u| ≤ 9*(Y:ℝ) :=
  (Finset.sum_le_sum fun u _ => delta_le w u (div_nonneg zero_le_one
    (SlotEuler.upper (show 1 < w by omega)).1.le)).trans (mass hw hY)

end BPSW.MarginSieve

#check @BPSW.MarginSieve.mass
#check @BPSW.MarginSieve.bound
#print axioms BPSW.MarginSieve.mass
#print axioms BPSW.MarginSieve.bound
