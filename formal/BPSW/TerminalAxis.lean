import BPSW.SlotWeight
import Mathlib.Algebra.Order.Group.MinMax

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.TerminalAxis

private theorem denom {R : ℕ} (p : ℕ) (hR : 0 < R) (x : ℝ) :
    let d := max ((↑(4*p+1:ℕ):ℝ)/R) x
    0 < d ∧ 1 ≤ (R:ℝ)*d := by
  dsimp only
  have hp : (1 : ℝ) ≤ (↑(4*p+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd : (↑(4*p+1:ℕ):ℝ)/R ≤ max ((↑(4*p+1:ℕ):ℝ)/R) x := le_max_left _ _
  refine ⟨(div_pos (zero_lt_one.trans_le hp) hR').trans_le hd, ?_⟩
  simpa only [mul_comm] using hp.trans ((div_le_iff₀ hR').mp hd)

private theorem cut_bound (p R : ℕ) (x : ℝ) :
    0 ≤ MassRamp.cut p R x ∧ MassRamp.cut p R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem bound {R : ℕ} (p : ℕ) (hR : 0 < R) (x : ℝ) :
    0 ≤ SlotWeight.axis p R x ∧ SlotWeight.axis p R x ≤ R := by
  obtain ⟨hpos, hscale⟩ := denom p hR x
  exact ⟨div_nonneg (cut_bound p R x).1 hpos.le,
    (div_le_iff₀ hpos).mpr ((cut_bound p R x).2.trans hscale)⟩

private theorem cut_lip (p R : ℕ) (x y : ℝ) :
    |MassRamp.cut p R x - MassRamp.cut p R y| ≤ ((R:ℝ)/2) * |x-y| := by
  let z (t : ℝ) := ((R:ℝ)*t - (↑(4*p+1:ℕ):ℝ))/2
  have he : z x - z y = ((R:ℝ)/2)*(x-y) := by dsimp [z]; ring
  change |min 1 (max 0 (z x)) - min 1 (max 0 (z y))| ≤ _
  calc
    _ ≤ |max 0 (z x) - max 0 (z y)| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 (z x) - max 0 (z y)))] using
        abs_min_sub_min_le_max 1 (max 0 (z x)) 1 (max 0 (z y))
    _ ≤ |z x - z y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (z x - z y))] using
        abs_max_sub_max_le_max 0 (z x) 0 (z y)
    _ = _ := by rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)/2)]

theorem lip {R : ℕ} (p : ℕ) (hR : 0 < R) (x y : ℝ) :
    |SlotWeight.axis p R x - SlotWeight.axis p R y| ≤ (2*(R:ℝ)^2) * |x-y| := by
  let c := MassRamp.cut p R
  let d (t : ℝ) := max ((↑(4*p+1:ℕ):ℝ)/R) t
  have hx : 0 < d x := (denom p hR x).1
  have hy : 0 < d y := (denom p hR y).1
  have hn : 0 ≤ 1/(d x*d y) := div_nonneg zero_le_one (mul_nonneg hx.le hy.le)
  have hr (t : ℝ) : 1 / d t ≤ (R:ℝ) :=
    (div_le_iff₀ (denom p hR t).1).mpr (denom p hR t).2
  have hInv : 1/(d x*d y) ≤ (R:ℝ)^2 := calc
    _ = (1/d x)*(1/d y) := by rw [div_mul_div_comm, one_mul]
    _ ≤ (R:ℝ)*(R:ℝ) := mul_le_mul (hr x) (hr y) (div_nonneg zero_le_one hy.le) (Nat.cast_nonneg _)
    _ = _ := by rw [pow_two]
  have hD : |d y - d x| ≤ |x-y| := calc
    _ ≤ |y-x| := by
      unfold d
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (y - x))] using
        abs_max_sub_max_le_max ((↑(4*p+1:ℕ):ℝ)/R) y ((↑(4*p+1:ℕ):ℝ)/R) x
    _ = _ := abs_sub_comm y x
  have hFirst : |(c x-c y)*(1/d x)| ≤ (((R:ℝ)/2)*|x-y|)*(R:ℝ) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hx.le)]
    exact mul_le_mul (cut_lip p R x y) (hr x) (div_nonneg zero_le_one hx.le) (by positivity)
  have hSecond : |c y*((d y-d x)*(1/(d x*d y)))| ≤ |x-y| * (R:ℝ)^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (cut_bound p R y).1, abs_of_nonneg hn]
    have hmul := mul_le_mul hD hInv hn (abs_nonneg (x-y))
    calc
      _ ≤ 1 * (|x-y| * (R:ℝ)^2) :=
        mul_le_mul (cut_bound p R y).2 hmul (mul_nonneg (abs_nonneg _) hn) zero_le_one
      _ = _ := one_mul _
  have he : c x/d x-c y/d y = (c x-c y)*(1/d x)+c y*((d y-d x)*(1/(d x*d y))) := by
    field_simp [hx.ne', hy.ne']
    ring
  change |c x/d x-c y/d y| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg (R:ℝ)) (abs_nonneg (x-y))]

end BPSW.TerminalAxis

#check @BPSW.TerminalAxis.bound
#check @BPSW.TerminalAxis.lip
#print axioms BPSW.TerminalAxis.bound
#print axioms BPSW.TerminalAxis.lip
