import BPSW.ScoreBand
import BPSW.SieveDyadic

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.BoxRate

noncomputable def cost (s d K : ℕ) : ℝ :=
  80000 * ScoreInverse.top 3 * ((2 : ℝ)^K * Real.sqrt (784*(d : ℝ)/s) + 3840/(d : ℝ))

private theorem top_three_pos : 0 < ScoreInverse.top 3 := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  unfold ScoreInverse.top
  norm_num
  linarith

private theorem log_pow_le (r : ℕ) : Real.log (((2 : ℕ)^r : ℕ) : ℝ) ≤ r := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.2 (Nat.cast_nonneg (α := ℝ) r)

private theorem half_le_log_pow (r : ℕ) : (r : ℝ) / 2 ≤ Real.log (((2 : ℕ)^r : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1 (Nat.cast_nonneg (α := ℝ) r)

private theorem half_le_log_succ (r : ℕ) :
    (r : ℝ) / 2 ≤ Real.log ((((2 : ℕ)^r : ℕ) : ℝ) + 1) :=
  (half_le_log_pow r).trans (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one))

/-- The cost bound uses the exact relations between the dyadic exponents. -/
theorem bound {s d K l t y z b j : ℕ} (hs : 0 < s) (hd : 0 < d) (hl : 0 < l)
    (hsl : s ≤ l) (ht : t*s = l) (hy : y*(2*d) = l) (hz : z*40000 = l)
    (hb : b*20 = l) (hj : j*d = l) :
    (l : ℝ) * ScoreBand.fee (2^t) (2^y) (2^z) (2^b) K j ≤ cost s d K := by
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hl₀ : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have htEq : (t : ℝ) = (l : ℝ)/s := (eq_div_iff hs₀.ne').mpr (by exact_mod_cast ht)
  have hyEq : (y : ℝ) * (2*(d : ℝ)) = l := by exact_mod_cast hy
  have hzEq : (z : ℝ) * 40000 = l := by exact_mod_cast hz
  have hbEq : (b : ℝ) * 20 = l := by exact_mod_cast hb
  have hjEq : (j : ℝ) * d = l := by exact_mod_cast hj
  have hlogY : (l : ℝ)/(4*d) ≤ Real.log ((((2 : ℕ)^y : ℕ) : ℝ) + 1) := by
    refine le_trans ?_ (half_le_log_succ y)
    rw [← hyEq]
    field_simp [hd₀.ne']
    linarith
  have hlogZ : (l : ℝ)/80000 ≤ Real.log ((((2 : ℕ)^z : ℕ) : ℝ) + 1) := by
    refine le_trans ?_ (half_le_log_succ z)
    rw [← hzEq]
    linarith
  have hlogB : (l : ℝ)/40 ≤ Real.log (((2 : ℕ)^b : ℕ) : ℝ) := by
    refine le_trans ?_ (half_le_log_pow b)
    rw [← hbEq]
    linarith
  have htop : ScoreInverse.top (2^t) ≤ 196*((l : ℝ)/s) := by
    have h₁ : 1 ≤ (l : ℝ)/s := (le_div_iff₀ hs₀).mpr (by simpa using (Nat.cast_le.mpr hsl : (s : ℝ) ≤ l))
    have htLog := log_pow_le t
    rw [htEq] at htLog
    unfold ScoreInverse.top
    linarith
  have hArg :
      ScoreInverse.top (2^t) / Real.log ((((2 : ℕ)^y : ℕ) : ℝ) + 1) ≤ 784*(d : ℝ)/s := by
    have hden : 0 < (l : ℝ)/(4*d) := by positivity
    calc
      _ ≤ (196*((l : ℝ)/s)) / Real.log ((((2 : ℕ)^y : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_right htop (hden.trans_le hlogY).le
      _ ≤ (196*((l : ℝ)/s)) / ((l : ℝ)/(4*d)) :=
        div_le_div_of_nonneg_left (by positivity) hden hlogY
      _ = _ := by
        field_simp [hs₀.ne', hd₀.ne', hl₀.ne']
        ring
  have hToll : 96*(j : ℝ)/Real.log (((2 : ℕ)^b : ℕ) : ℝ) ≤ 3840/(d : ℝ) := by
    calc
      _ ≤ 96*(j : ℝ)/((l : ℝ)/40) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogB
      _ = _ := by
        field_simp [hd₀.ne', hl₀.ne']
        linarith [hjEq]
  have hFront :
      (l : ℝ) * (ScoreInverse.top 3 / Real.log ((((2 : ℕ)^z : ℕ) : ℝ) + 1)) ≤
        80000 * ScoreInverse.top 3 := by
    have hp : (0 : ℝ) < (l : ℝ)/80000 := by positivity
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left top_three_pos.le hp hlogZ) hl₀.le
    refine h.trans_eq ?_
    field_simp [hl₀.ne']
  have hFrontNonneg : 0 ≤ 80000 * ScoreInverse.top 3 := mul_nonneg (by norm_num) top_three_pos.le
  rw [ScoreBand.fee, ← mul_assoc, cost]
  apply mul_le_mul hFront _ _ hFrontNonneg
  · exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hArg) (by positivity)) hToll
  · exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (div_nonneg (by positivity) ((show (0 : ℝ) < (l : ℝ)/40 by positivity).trans_le hlogB).le)

/-- Choose the toll cutoff before the slot parameter and the marking exponent. -/
theorem small (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ K : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀,
      2 * Real.exp 7 * cost s d K ≤ c/4 := by
  let A : ℝ := 2 * Real.exp 7 * (80000 * ScoreInverse.top 3)
  have hA : 0 < A := by dsimp [A]; exact mul_pos (by positivity) (mul_pos (by norm_num) top_three_pos)
  let ε := c/(8*A)
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (3840 / ε)
  refine ⟨d₀, fun d hd K => ?_⟩
  have hD : 3840 / ε < (d : ℝ) := hd₀.trans_le (Nat.cast_le.mpr hd)
  have hD₀ : (0 : ℝ) < d := (div_nonneg (by norm_num) hε.le).trans_lt hD
  have hD' : 3840 / (d : ℝ) ≤ ε := (div_le_iff₀ hD₀).mpr
    (by simpa [mul_comm] using ((div_le_iff₀ hε).mp hD.le))
  let r := ε / (2 : ℝ)^K
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (784*(d : ℝ)/r^2)
  refine ⟨s₀, fun s hs => ?_⟩
  have hS : 784*(d : ℝ)/r^2 < (s : ℝ) := hs₀.trans_le (Nat.cast_le.mpr hs)
  have hS₀ : (0 : ℝ) < s := (div_nonneg (by positivity) (sq_nonneg _)).trans_lt hS
  have hrad : 784*(d : ℝ)/(s : ℝ) ≤ r^2 := (div_le_iff₀ hS₀).mpr
    (by simpa [mul_comm] using ((div_le_iff₀ (pow_pos hr 2)).mp hS.le))
  have hsqrt : Real.sqrt (784*(d : ℝ)/s) ≤ r :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq hr.le)
  have hrw : (2 : ℝ)^K * r = ε := by
    dsimp [r]
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hmark := (mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (2 : ℝ)^K by positivity)).trans_eq hrw
  calc
    _ = A * ((2 : ℝ)^K * Real.sqrt (784*(d : ℝ)/s) + 3840/(d : ℝ)) := by
      unfold cost
      dsimp [A]
      ring
    _ ≤ A * (ε+ε) := mul_le_mul_of_nonneg_left (add_le_add hmark hD') hA.le
    _ = c/4 := by
      dsimp [ε]
      field_simp [hA.ne']
      ring

end BPSW.BoxRate

#check @BPSW.BoxRate.bound
#check @BPSW.BoxRate.small
#print axioms BPSW.BoxRate.bound
#print axioms BPSW.BoxRate.small
