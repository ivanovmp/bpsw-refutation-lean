import BPSW.MarkInterval
import BPSW.MarkTail

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkFee


open BPSW.SlotPrice BPSW.MassClass BPSW.MarkModel BPSW.MarkInterval
variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z L b d K : ℕ} {h ε : ℝ}

theorem bound (he : 0 ≤ ε) (hw : 1 < w) (hz : w ≤ z) (hb : 1 ≤ b) (hh : 0 ≤ h)
    (hl : (b:ℝ)^2 * (z:ℝ)^880 ≤ (L:ℝ)) (ht : h * V z ≤ 7040*d)
    (hc : h + C w ≤ 197 * b) (hS : ∀ p ∈ S, b^2 < p)
    (hi : I.card ≤ K) (hp : ∑ i ∈ I, E (P i) ≤ ε) :
    fee h w z L I P S ≤ 2*(7040*(d:ℝ)+1)*ε + (197*K+394)/b := by
  have hw' : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hv := (SlotEuler.upper (hw.trans_le hz)).1
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hz' : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hl' : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hl
  have h1 : 2 * (h * V z + 1) * (∑ i ∈ I, E (P i)) ≤ 2*(7040*(d:ℝ)+1)*ε := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*(h*V z+1))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) he
  have h2 : I.card * (h * (z:ℝ)^880 + C w * (w:ℝ)^880) / L ≤ 197 * K / (b:ℝ) := by
    have hu : h * (z:ℝ)^880 + C w * (w:ℝ)^880 ≤ 197 * b * (z:ℝ)^880 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg w) (Nat.cast_le.mpr hz) _) hw')
    apply (div_le_div_iff₀ hl' hb').mpr
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hi) hu
      (by positivity) (Nat.cast_nonneg _)) hb'.le) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 197*(K:ℝ)))
    ring
  have h3 : 2 * (h+C w) * (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2) ≤ 394/(b:ℝ) := by
    have hm := MarkTail.bound (Nat.one_le_pow 2 b hb) hS
    rw [Nat.cast_pow] at hm
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
      hm (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [fee,add_div (197*(K:ℝ)),← add_assoc]
  exact add_le_add (add_le_add h1 h2) h3

end BPSW.MarkFee

#check @BPSW.MarkFee.bound
#print axioms BPSW.MarkFee.bound
