import BPSW.SlotEuler
import BPSW.SieveDyadic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.BalanceMoments

variable {b v w M : ℕ} (a : ShortPair.Pack (PrimeMask.mask 1 w) M w)

theorem raw (hv : 1 ≤ v) (hw : w = 2^v) :
    1/MassClass.V w ≤ 196*(v : ℝ) ∧
    (∑ F ∈ a.U, 1/(modulus F : ℝ)) ≤ 98*(v : ℝ) ∧
    (∑ F ∈ a.U, ShortLogMoment.value F) ≤ 2352*(v : ℝ)^2 := by
  let S := PrimeMask.mask 1 w
  have hw₁ : 1 < w := by
    rw [hw]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (show 0 < v from hv)
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hlog : Real.log w ≤ v := by
    rw [hw, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right hv₀ SieveDyadic.log_bounds.2
  have hp : Primes S := PrimeMask.prime 1 w
  have hle (p : ℕ) (h : p ∈ S) : p ≤ w := (PrimeMask.mem.mp h).2.1
  have hsubset : a.U ⊆ S.powerset := fun _ h => Finset.mem_powerset.mpr (a.iu _ h)
  have hV : 1/MassClass.V w ≤ 196*(v : ℝ) := by
    linarith only [(SlotEuler.upper hw₁).2, hlog, hvR]
  have hmass : ShortLogMoment.mass S ≤ 98*(v : ℝ) := by
    linarith only [ShortTruncate.mertens hw₁ hp hle, hlog, hvR]
  have hcost : ShortLogMoment.cost S ≤ 24*(v : ℝ) :=
    (ShortLogSum.bound w hw₁.le S hp hle).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  refine ⟨hV, ?_, ?_⟩
  · rw [ShortLogMoment.total] at hmass
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans hmass
  · calc
      _ ≤ ∑ F ∈ S.powerset, ShortLogMoment.value F := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset fun F hF _ => ?_
        have hprod : 1 ≤ modulus F :=
          Finset.prod_pos fun p hp' => (hp p (Finset.mem_powerset.mp hF hp')).pos
        unfold ShortLogMoment.value
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hprod)) (by positivity)
      _ ≤ ShortLogMoment.cost S * ShortLogMoment.mass S := ShortLogMoment.moment hp
      _ ≤ (24*(v : ℝ)) * (98*(v : ℝ)) :=
        mul_le_mul hcost hmass (ShortLogMoment.pos _) (by positivity)
      _ = _ := by ring

theorem bounds (hv : 10^6 ≤ v) (hb : v^4 ≤ b) (hw : w = 2^v) :
    1/MassClass.V w ≤ (b : ℝ) ∧
    (2 * (∑ F ∈ a.U, 1/(modulus F : ℝ))) / MassClass.V w ≤ (b : ℝ) ∧
    (2 * (∑ F ∈ a.U, ShortLogMoment.value F)) / MassClass.V w ≤ (b : ℝ) := by
  have hv₁ : 1 ≤ v := by omega
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv₁
  have hvL : (921984 : ℝ) ≤ v := by exact_mod_cast (show 921984 ≤ v by omega)
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hbR : (v : ℝ)^4 ≤ b := by exact_mod_cast hb
  obtain ⟨hV, hmass, hlog⟩ := raw a hv₁ hw
  have hw₁ : 1 < w := by
    rw [hw]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (show 0 < v from hv₁)
  have hV₀ : 0 ≤ 1/MassClass.V w := div_nonneg zero_le_one (SlotEuler.upper hw₁).1.le
  have hbig : 921984*(v : ℝ)^3 ≤ b := by
    exact (mul_le_mul_of_nonneg_right hvL (by positivity)).trans
      (by rw [← pow_succ']; exact hbR)
  have hsmall : (v : ℝ) ≤ (v : ℝ)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hvR (by decide : 1 ≤ 3))
  have hmiddle : (v : ℝ)^2 ≤ (v : ℝ)^3 := pow_le_pow_right₀ hvR (by decide : 2 ≤ 3)
  refine ⟨hV.trans ((mul_le_mul (by norm_num) hsmall hv₀ (by norm_num)).trans hbig), ?_, ?_⟩
  · calc
      _ = (2 * (∑ F ∈ a.U, 1/(modulus F : ℝ))) * (1/MassClass.V w) := by ring
      _ ≤ (2*(98*(v : ℝ)))*(196*(v : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hV hV₀ (by positivity)
      _ = 38416*(v : ℝ)^2 := by ring
      _ ≤ 921984*(v : ℝ)^3 := mul_le_mul (by norm_num) hmiddle (by positivity) (by norm_num)
      _ ≤ _ := hbig
  · calc
      _ = (2 * (∑ F ∈ a.U, ShortLogMoment.value F)) * (1/MassClass.V w) := by ring
      _ ≤ (2*(2352*(v : ℝ)^2))*(196*(v : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hV hV₀ (by positivity)
      _ = 921984*(v : ℝ)^3 := by ring
      _ ≤ _ := hbig

end BPSW.BalanceMoments

#check @BPSW.BalanceMoments.raw
#check @BPSW.BalanceMoments.bounds
#print axioms BPSW.BalanceMoments.raw
#print axioms BPSW.BalanceMoments.bounds
