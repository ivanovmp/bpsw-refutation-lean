import BPSW.MarkScale
import BPSW.StairScale

set_option Elab.async false
set_option exponentiation.threshold 12000

open Filter BPSW.BoxDyadic

namespace BPSW.MarkPower

theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let k := b / d
      let z : ℕ := 2 ^ (k / 1760)
      let L : ℕ := 2 ^ k
      (b : ℝ)^2 * (z : ℝ)^880 ≤ (L : ℝ) := by
  filter_upwards [MarkScale.eventual hs hd, MarginScales.eventual hs hd,
    eventually_ge_atTop ((2:ℕ) ^ (16*d))] with m hmark hmargin hm
  let b := bits s m
  let k := b / d
  let z : ℕ := 2 ^ (k / 1760)
  let L : ℕ := 2 ^ k
  change (b : ℝ)^2 * (z : ℝ)^880 ≤ (L : ℝ)
  have hs0 : 0 < s := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hstair := StairScale.bounds hd hmargin.2.2.2.1 hmargin.2.2.2.2 (hm.trans hmb)
  have hb : (b^2)^2 ≤ L :=
    (Nat.pow_le_pow_left hstair.2.1 2).trans hstair.2.2.2
  have hz : (z^880)^2 ≤ L := calc
    _ ≤ ((2:ℕ) ^ (k / 2))^2 := Nat.pow_le_pow_left hmark.2.2.2.2.1 2
    _ ≤ L := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k 2)
  have hb' : ((b : ℝ)^2)^2 ≤ (L : ℝ) := by exact_mod_cast hb
  have hz' : ((z : ℝ)^880)^2 ≤ (L : ℝ) := by exact_mod_cast hz
  apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg L)).mp
  rw [mul_pow]
  simpa only [pow_two (L : ℝ)] using
    (mul_le_mul hb' hz' (by positivity) (Nat.cast_nonneg L))

end BPSW.MarkPower

#check @BPSW.MarkPower.eventual
#print axioms BPSW.MarkPower.eventual
