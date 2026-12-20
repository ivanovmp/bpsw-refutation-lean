import BPSW.NegFifteenClass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldGap

open NegFifteenClass OldProjection NegFifteenPhysical

private theorem scale (L : ℕ) {u V : ℝ} (hv : 0 < V)
    (h : ((L : ℝ) + 1) * Real.log (2*V) < u) :
    2*V * Real.exp (-u) < (1 / (2*V)) ^ L := by
  have hh : (2*V)^(L+1) < Real.exp u := by
    rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_pow, one_pow, div_lt_div_iff₀
    (Real.exp_pos _) (by positivity), one_mul]
  rwa [pow_succ'] at hh

private theorem retention (t : ℕ) {C q : ℝ} (hq : q ≤ 1/2) (hc : 2^t ≤ C) :
    1 ≤ C * (1-q)^t := by
  calc
    _ = (2:ℝ)^t * (1/2)^t := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul hc (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (by positivity) (le_trans (by positivity) hc)

private theorem loss (s : ℕ) {p q e : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1/2) (he : 0 ≤ e) (hes : e ≤ s) :
    (1-q)^s + Real.exp (-(q*(1-q)*e)/2) ≤ 2 * Real.exp (-(p*e/4)) := by
  rw [two_mul]
  apply add_le_add
  · have hh : 1-q ≤ Real.exp (-q) := by
      convert Real.add_one_le_exp (-q) using 1
      ring
    refine (pow_le_pow_left₀ (by linarith) hh s).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hb := mul_le_mul hpq hes he (hp.trans hpq)
    nlinarith
  · rw [Real.exp_le_exp]
    have hb : p * (1/2) ≤ q * (1-q) :=
      mul_le_mul hpq (by linarith) (by norm_num) (hp.trans hpq)
    linarith [mul_le_mul_of_nonneg_right hb he]

/-- It suffices to bound the cardinality of the ambient group. -/
theorem fourier_gap (s L t : ℕ) {p q e G H V : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1/2) (he : 0 ≤ e) (hes : e ≤ s)
    (hg : 2^t ≤ G) (hh : 1 ≤ H) (hv : G * H ≤ V)
    (hlog : ((L : ℝ) + 1) * Real.log (2*V) < p*e/4) :
    V * ((1-q)^s + Real.exp (-(q*(1-q)*e)/2)) <
      G * H * ((1-q)^t * (1 / G / H / 2) ^ L) := by
  have hgh : 2^t ≤ G * H := hg.trans (le_mul_of_one_le_right
    (le_trans (by positivity) hg) hh)
  have hpos : 0 < G * H := lt_of_lt_of_le (by positivity) hgh
  have hvpos := hpos.trans_le hv
  calc
    _ ≤ V * (2 * Real.exp (-(p*e/4))) :=
      mul_le_mul_of_nonneg_left (loss s hp hpq hq he hes) hvpos.le
    _ = 2*V * Real.exp (-(p*e/4)) := by ring
    _ < (1/(2*V))^L := scale L hvpos hlog
    _ ≤ (1/(2*(G*H)))^L := pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith)) _
    _ ≤ _ := by
      rw [← mul_assoc (G*H), div_div, div_div, ← mul_assoc G H 2, mul_comm (G * H) (2 : ℝ)]
      exact le_mul_of_one_le_left (by positivity) (retention t hq hgh)

theorem gap_of_bounds {d Q R : ℕ} [NeZero d] [NeZero Q] [NeZero R]
    (B : Finset ℕ) (K : Subgroup (ZMod Q)ˣ) (L t E : ℕ) {p q e : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1/2) (he : 0 ≤ e)
    (hs : 0 < B.card) (hes : e ≤ B.card)
    (ht : 2^t ≤ Fintype.card (oldGroup (ZMod d)ˣ K E))
    (hcoll : 64 * L * (B.card : ℝ) * (p * Fintype.card (lateGroup (ZMod R)ˣ E))^2 ≤ 1)
    (hlog : ((L : ℝ) + 1) * Real.log (2 * Fintype.card (V d Q R)) < p*e/4) :
    Gap B p q e L t E R K d := by
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ E
  have hh : 0 < Fintype.card H := Fintype.card_pos
  constructor
  · refine ⟨4 * (B.card : ℝ) * (2*p*Fintype.card H), by positivity, ?_, ?_⟩
    · exact le_of_eq (by ring)
    · change 64 * L * (B.card : ℝ) * (p * Fintype.card H)^2 ≤ 1 at hcoll
      linarith
  · have hc : Fintype.card G * Fintype.card H ≤ Fintype.card (V d Q R) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_le_of_surjective (project K E) (project_onto K E)
    rw [Fintype.card_prod (α := G) (β := H), Nat.cast_mul]
    exact fourier_gap B.card L t (G := Fintype.card G) (H := Fintype.card H) hp.le hpq hq he hes (by exact_mod_cast ht)
      (by exact_mod_cast (show 1 ≤ Fintype.card H from hh)) (by exact_mod_cast hc) hlog

end BPSW.OldGap
#check @BPSW.OldGap.fourier_gap
#print axioms BPSW.OldGap.fourier_gap
#check @BPSW.OldGap.gap_of_bounds
#print axioms BPSW.OldGap.gap_of_bounds
