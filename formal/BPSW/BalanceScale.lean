import BPSW.BalanceDepth
import BPSW.SlotCut

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open Filter

namespace BPSW.BalanceScale

theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := BoxDyadic.bits s m
      let v := SlotCut.index s m
      let w := SlotCut.W s m
      ∃ r : ℕ, Even r ∧ 1 < w ∧ 10^6 ≤ v ∧
        ShortTail.fee r ≤ 1/(b : ℝ)^1000 ∧
        2 * TwistPrice.width (10000*d) b * Real.log (↑(w^(2*r+4) : ℕ) : ℝ) ≤ Real.log 2 ∧
        ∀ H : ℕ, 2^(b/d) ≤ H →
          w < H ∧ (↑(w^(2*r+4) : ℕ) : ℝ)*w/MassClass.V w ≤ (H : ℝ)/(b : ℝ)^1000 := by
  let T := max (10^6 : ℕ) (10^9*d)
  filter_upwards [eventually_ge_atTop (T^4)] with m hm
  let b := BoxDyadic.bits s m
  let v := SlotCut.index s m
  let w := SlotCut.W s m
  let r := BalanceDepth.depth v
  have hs₀ : 0 < s := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hT : T ≤ v := (SlotCut.root s m T).mpr (hm.trans hmb)
  have hvM : 10^6 ≤ v := (le_max_left _ _).trans hT
  have hvD : 10^9*d ≤ v := (le_max_right _ _).trans hT
  have hv : 1 ≤ v := by omega
  have hlo : v^4 ≤ b := (SlotCut.root s m v).mp le_rfl
  have hhi' : b < (v+1)^4 := by
    apply lt_of_not_ge
    intro hh
    have hv' : v+1 ≤ v := (SlotCut.root s m (v+1)).mpr hh
    omega
  have hhi : b ≤ 2^(4*v) := hhi'.le.trans (by
    rw [mul_comm 4 v, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)
  have hb : 0 < b := (Nat.pow_pos (by omega : 0 < v)).trans_le hlo
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hw : 1 < w := by
    change 1 < 2^v
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega : 0 < v)
  refine ⟨r, BalanceDepth.depth_even v, hw, hvM, BalanceDepth.fee hb hhi,
    BalanceDepth.width hv hvD hlo hhi, ?_⟩
  intro H hH
  obtain ⟨hwH, hsize⟩ := BalanceDepth.size (by omega : 0 < d) hv hvD hlo hhi
  refine ⟨hwH.trans_le hH, ?_⟩
  have hnum : w^(2*r+4)*w*(196*v)*b^1000 ≤ H := by
    rw [← pow_succ]
    exact hsize.trans hH
  have hnumR : (↑(w^(2*r+4) : ℕ) : ℝ)*w*(196*(v : ℝ))*(b : ℝ)^1000 ≤ H := by
    exact_mod_cast hnum
  have hVinv : 1/MassClass.V w ≤ 196*(v : ℝ) := by
    have h := (SlotEuler.upper hw).2
    have hlog : Real.log (w : ℝ) ≤ v := BalanceDepth.log_cutoff v
    have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith only [h, hlog, hvR]
  calc
    _ = ((↑(w^(2*r+4) : ℕ) : ℝ)*w)*(1/MassClass.V w) := by ring
    _ ≤ ((↑(w^(2*r+4) : ℕ) : ℝ)*w)*(196*(v : ℝ)) :=
      mul_le_mul_of_nonneg_left hVinv (by positivity)
    _ ≤ _ := (le_div_iff₀ (pow_pos hbR _)).2 hnumR

end BPSW.BalanceScale

#check @BPSW.BalanceScale.eventual
#print axioms BPSW.BalanceScale.eventual
