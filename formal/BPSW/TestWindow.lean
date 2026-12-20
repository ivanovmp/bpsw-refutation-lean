import BPSW.TestSpectrum
import Mathlib.Algebra.Order.Floor.Semiring

set_option Elab.async false

open Real

namespace BPSW.TestWindow

/-- At scale F, the upper integer rounding of 2.3 log(F) / log(x)
satisfies the moment bounds used by the conductor estimate. -/
noncomputable def of_scale {x : ℕ} (hx : 1 < x) (F : ℝ)
    (hF : 1 ≤ F) (hlower : 100 * log 2 ≤ log F / 3)
    (hsep : 100 * log x ≤ log F)
    (hcap : 23 * log F / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ)) :
    TestSpectrum.Window x := by
  let L : ℝ := 23 * log F / (10 * log x)
  let j : ℕ := ⌈L⌉₊
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hlogx : 0 < log x := Real.log_pos hx'
  have hDen : 0 < 10 * log x := by positivity
  have hlogF : 0 < log F := by linarith only [hlogx, hsep]
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hj : 0 < j := Nat.ceil_pos.mpr hL
  have hjLower : L ≤ (j : ℝ) := Nat.le_ceil L
  have hjUpper : (j : ℝ) < L + 1 := Nat.ceil_lt_add_one hL.le
  refine ⟨F, j, hj, hF, hlower, ?_, ?_, ?_⟩
  · have hjReal : 0 < (j : ℝ) := by exact_mod_cast hj
    have hlog := Real.log_le_log hjReal (hjUpper.le.trans hcap)
    rw [Real.log_rpow (zero_lt_one.trans hx')] at hlog
    linarith only [hlog]
  · have h := (div_le_iff₀ hDen).mp hjLower
    nlinarith only [h]
  · have hSub : (j : ℝ) - 1 < L := by linarith only [hjUpper]
    have h := (lt_div_iff₀ hDen).mp hSub
    nlinarith only [h, hsep]

@[simp]
theorem of_scale_F {x : ℕ} (hx : 1 < x) (F : ℝ)
    (hF : 1 ≤ F) (hlower : 100 * log 2 ≤ log F / 3)
    (hsep : 100 * log x ≤ log F)
    (hcap : 23 * log F / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ)) :
    (of_scale hx F hF hlower hsep hcap).F = F := rfl

/-- Adjacent dyadic intervals cover the full stated range. -/
theorem dyadic_cover {F₀ m : ℝ} (hF₀ : 0 ≤ F₀) (hlo : F₀ ≤ m)
    (k : ℕ) (hhi : m ≤ (2 : ℝ) ^ k * F₀) :
    ∃ i : Fin (k + 1), (2 : ℝ) ^ i.val * F₀ ≤ m ∧
      m ≤ 2 * ((2 : ℝ) ^ i.val * F₀) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    change (2 : ℝ) ^ 0 * F₀ ≤ m ∧ m ≤ 2 * ((2 : ℝ) ^ 0 * F₀)
    simp only [pow_zero, one_mul] at hhi ⊢
    exact ⟨hlo, hhi.trans (by linarith only [hF₀])⟩
  | succ k ih =>
    by_cases h : m ≤ (2 : ℝ) ^ k * F₀
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · have hNext : (2 : ℝ) ^ (k + 1) * F₀ = 2 * ((2 : ℝ) ^ k * F₀) := by
        rw [pow_succ]
        ring
      exact ⟨⟨k, by omega⟩, (lt_of_not_ge h).le, hhi.trans_eq hNext⟩

/-- Construct the dyadic windows and give their scales and covering property.
The lower conditions need only be checked at F₀ and the moment cap at 2ᵏF₀. -/
theorem exists_dyadic {x : ℕ} (hx : 1 < x) {F₀ : ℝ} (hF₀ : 1 ≤ F₀)
    (hlower : 100 * log 2 ≤ log F₀ / 3)
    (hsep : 100 * log x ≤ log F₀) (k : ℕ)
    (hcap : 23 * log ((2 : ℝ) ^ k * F₀) / (10 * log x) + 1 ≤
      (x : ℝ) ^ (1 / 200 : ℝ)) :
    ∃ v : Fin (k + 1) → TestSpectrum.Window x,
      (∀ i, (v i).F = (2 : ℝ) ^ i.val * F₀) ∧
      ∀ m : ℝ, F₀ ≤ m → m ≤ (2 : ℝ) ^ k * F₀ →
        ∃ i, (v i).F ≤ m ∧ m ≤ 2 * (v i).F := by
  have hpos : 0 < F₀ := zero_lt_one.trans_le hF₀
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hDen : 0 < 10 * log x := by
    have hlogx := Real.log_pos hx'
    positivity
  let scale (i : Fin (k + 1)) := (2 : ℝ) ^ i.val * F₀
  have hMin (i : Fin (k + 1)) : F₀ ≤ scale i := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hpos.le
  have hMax (i : Fin (k + 1)) : scale i ≤ (2 : ℝ) ^ k * F₀ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)) hpos.le
  have hCap (i : Fin (k + 1)) :
      23 * log (scale i) / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
    refine (add_le_add ?_ le_rfl).trans hcap
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (hpos.trans_le (hMin i)) (hMax i))
        (by norm_num : (0 : ℝ) ≤ 23)) hDen.le
  let v (i : Fin (k + 1)) : TestSpectrum.Window x :=
    of_scale hx (scale i) (hF₀.trans (hMin i))
      (hlower.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos (hMin i)) (by norm_num)))
      (hsep.trans (Real.log_le_log hpos (hMin i))) (hCap i)
  have heq (i : Fin (k + 1)) : (v i).F = (2 : ℝ) ^ i.val * F₀ := rfl
  refine ⟨v, heq, ?_⟩
  intro m hm hm'
  obtain ⟨i, hi⟩ := dyadic_cover hpos.le hm k hm'
  exact ⟨i, by simpa only [heq] using hi⟩

end BPSW.TestWindow

#check @BPSW.TestWindow.of_scale
#check @BPSW.TestWindow.of_scale_F
#check @BPSW.TestWindow.dyadic_cover
#check @BPSW.TestWindow.exists_dyadic
#print axioms BPSW.TestWindow.of_scale
#print axioms BPSW.TestWindow.of_scale_F
#print axioms BPSW.TestWindow.dyadic_cover
#print axioms BPSW.TestWindow.exists_dyadic
