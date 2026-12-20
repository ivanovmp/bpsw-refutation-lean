import BPSW.BandGrid
import Mathlib.Analysis.SpecificLimits.Normed

set_option Elab.async false
set_option maxHeartbeats 650000

open Filter

namespace BPSW.BandBudget

private theorem eventually_pow (c k : ℕ) : ∀ᶠ n : ℕ in atTop, c * (n + 8)^k ≤ 2^n := by
  let C : ℕ := c * 9^k
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul
    (C : ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn h
  change (C : ℝ) * ((n:ℝ)^k / 2^n) < 1 at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  calc
    _ ≤ c * (9*n)^k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    _ = C * n^k := by
      change c * (9*n)^k = c * 9^k * n^k
      rw [mul_pow, mul_assoc]
    _ ≤ _ := by exact_mod_cast h.le

theorem eventual (K : ℕ) : ∀ᶠ b : ℕ in atTop,
    2 * (BandGrid.g K b + 8)^K ≤ b ∧
      K * (BandGrid.g K b + 8) ≤ 2^(Nat.log 2 b / 100) := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 ((eventually_pow 2 K).and (eventually_pow K 1))
  filter_upwards [BandGrid.grows K t, eventually_ge_atTop (1:ℕ)] with b htb hb
  let g := BandGrid.g K b
  let v := Nat.log 2 b
  have hg : g ≤ v / 100 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    calc
      _ ≤ g * (100 * (K + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ v := Nat.div_mul_le_self _ _
  have hg_exp : (2:ℕ)^g ≤ 2^(v / 100) := Nat.pow_le_pow_right (by decide) hg
  have hExp : (2:ℕ)^(v / 100) ≤ b :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.div_le_self v 100)).trans
      (Nat.pow_log_le_self 2 (show b ≠ 0 by omega))
  obtain ⟨hpow, hsum⟩ := ht g htb
  refine ⟨hpow.trans (hg_exp.trans hExp), ?_⟩
  exact (by simpa only [pow_one] using hsum : K * (g + 8) ≤ (2:ℕ)^g).trans hg_exp

end BPSW.BandBudget

#check @BPSW.BandBudget.eventual
#print axioms BPSW.BandBudget.eventual
