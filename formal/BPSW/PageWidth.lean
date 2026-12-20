import BPSW.SlotCut
import BPSW.SieveLandau
import BPSW.SieveDyadic

set_option Elab.async false
set_option maxHeartbeats 850000

open Filter

namespace BPSW.PageWidth

theorem scale {v : ℕ} (hv : 40000 ≤ v) :
    1/(v:ℝ)^2 ≤ SieveLandau.scale (2^(v+1)) := by
  have hvR : (40000:ℝ) ≤ v := by exact_mod_cast hv
  have hlog₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog₁
  rw [SieveLandau.scale, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 20000*((v:ℝ)+1) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hlog₁) (by norm_num)
    _ ≤ 20000*(2*(v:ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hvR]) (by norm_num)
    _ = 40000*(v:ℝ) := by ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hvR (Nat.cast_nonneg _)

theorem eventual {s : ℕ} (hs : 100 ≤ s) :
    ∀ᶠ m : ℕ in atTop, (BoxDyadic.bits s m)^64 ≤ SlotCut.W s m := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (SieveDyadic.dominates (↑((2:ℕ)^256):ℝ) 256)
  filter_upwards [eventually_ge_atTop ((max 1 T)^4)] with m hm
  let v := SlotCut.index s m
  have hs₀ : 0 < s := by omega
  have hmb : m ≤ BoxDyadic.bits s m :=
    Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hv : max 1 T ≤ v := (SlotCut.root s m (max 1 T)).mpr (hm.trans hmb)
  have hv₁ : 1 ≤ v := (le_max_left _ _).trans hv
  have hpower : (2:ℕ)^256 * v^256 ≤ 2^v := by
    exact_mod_cast (hT v ((le_max_right _ _).trans hv))
  have hhi : BoxDyadic.bits s m < (v+1)^4 := by
    apply lt_of_not_ge
    intro hh
    have hg : v+1 ≤ v := (SlotCut.root s m (v+1)).mpr hh
    omega
  change (BoxDyadic.bits s m)^64 ≤ (2:ℕ)^v
  calc
    _ ≤ ((v+1)^4)^64 := Nat.pow_le_pow_left hhi.le _
    _ ≤ ((2*v)^4)^64 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
    _ = (2:ℕ)^256*v^256 := by
      rw [← pow_mul]
      exact mul_pow _ _ _
    _ ≤ _ := hpower

end BPSW.PageWidth

#check @BPSW.PageWidth.scale
#check @BPSW.PageWidth.eventual
#print axioms BPSW.PageWidth.scale
#print axioms BPSW.PageWidth.eventual