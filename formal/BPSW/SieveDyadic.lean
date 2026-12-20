import BPSW.SieveLow
import Mathlib.Analysis.SpecificLimits.Normed

set_option Elab.async false
set_option maxHeartbeats 600000
open Filter BPSW.SieveLow

namespace BPSW.SieveDyadic

def bits (v : ℕ) := v^8 + 2*v^7
def lo (v : ℕ) := 2^(v^8)
def mid (v : ℕ) := 2^(v^8+v^7)
def hi (v : ℕ) := 2^(bits v)
def deg (v : ℕ) := 400*v^3
def cut (v : ℕ) := 2^v
def top (v : ℕ) := (cut v)^4

noncomputable def axis (v : ℕ) := ((v:ℝ)^8 + (v:ℝ)^7) * Real.log 2
noncomputable def width (v : ℕ) := (v:ℝ)^7 * Real.log 2
noncomputable def level (v : ℕ) := 16 * (v:ℝ)

theorem dominates (c : ℝ) (k : ℕ) : ∀ᶠ v : ℕ in atTop, c * (v:ℝ)^k ≤ (2:ℝ)^v := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with v hv
  change c * ((v:ℝ)^k / 2^v) < 1 at hv
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hv
  exact hv.le

theorem exp_bounds : (2:ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 4 := by
  constructor
  · linarith [Real.add_one_le_exp 1]
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have hh : 1/2 ≤ (Real.exp (1/2))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hh
  norm_num at hh
  rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add]
  exact (mul_le_mul hh hh (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem log_bounds : (1:ℝ)/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  exact ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩

variable {v n : ℕ}

theorem centre (v : ℕ) : Real.exp (axis v) = mid v := by
  have h := Real.exp_nat_mul (Real.log 2) (v^8+v^7)
  rw [Real.exp_log (by norm_num)] at h
  unfold axis mid
  push_cast at h ⊢
  exact h

theorem outer (v n : ℕ) (h : n ∉ Finset.Ioc (lo v) (hi v)) :
    Real.log n ≤ axis v - width v ∨ axis v + width v ≤ Real.log n := by
  rw [Finset.mem_Ioc,not_and_or,not_lt,not_le] at h
  have hl : Real.log (lo v) = axis v - width v := by
    unfold lo axis width
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hh : Real.log (hi v) = axis v + width v := by
    unfold hi bits axis width
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [← hl,← hh]
  rcases h with h|h
  · left
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp only [Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ lo v by change 0 < lo v; unfold lo; positivity))
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)
  · exact .inr (Real.log_le_log (by unfold hi; positivity) (Nat.cast_le.mpr h.le))

theorem axis_bounds (hv : 1 ≤ v) :
    (v:ℝ)^8/2 ≤ axis v ∧ axis v ≤ 2*(v:ℝ)^8 := by
  have h := pow_le_pow_right₀ (by exact_mod_cast hv : (1:ℝ) ≤ v) (by decide : 7 ≤ 8)
  unfold axis
  obtain ⟨hl,hh⟩ := log_bounds
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (v:ℝ)^8 + (v:ℝ)^7),pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 7],
    by nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (v:ℝ)^8 + (v:ℝ)^7)]⟩

theorem scale_eq (v : ℕ) :
    SieveLandau.scale (top v) = 1 / (80000*(v:ℝ)*Real.log 2) := by
  unfold SieveLandau.scale top cut
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem decay (hv : 1 ≤ v) :
    16*(v:ℝ) ≤ (deg v:ℝ) * (width v/(2*axis v+width v))^2 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hi : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v := by linarith
  have hh : 0 < width v := by unfold width; positivity
  have he : 2*axis v+width v = (2*(v:ℝ)+3)*width v := by unfold axis width; ring
  rw [he,mul_comm (2*(v:ℝ)+3),← div_div,div_self hh.ne']
  unfold deg
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by positivity : (0:ℝ) ≤ 21*(v:ℝ)+9)]

end BPSW.SieveDyadic

#check @BPSW.SieveDyadic.dominates
#check @BPSW.SieveDyadic.exp_bounds
#check @BPSW.SieveDyadic.log_bounds
#check @BPSW.SieveDyadic.centre
#check @BPSW.SieveDyadic.outer
#check @BPSW.SieveDyadic.axis_bounds
#check @BPSW.SieveDyadic.scale_eq
#check @BPSW.SieveDyadic.decay
#print axioms BPSW.SieveDyadic.dominates
#print axioms BPSW.SieveDyadic.exp_bounds
#print axioms BPSW.SieveDyadic.log_bounds
#print axioms BPSW.SieveDyadic.centre
#print axioms BPSW.SieveDyadic.outer
#print axioms BPSW.SieveDyadic.axis_bounds
#print axioms BPSW.SieveDyadic.scale_eq
#print axioms BPSW.SieveDyadic.decay
