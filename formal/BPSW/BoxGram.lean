import BPSW.SieveBilinear

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.BoxGram

private noncomputable def reciprocal (w : ℕ → ℝ) (i : Packet) (u : ℕ) : ℂ :=
  (↑((u : ℝ)⁻¹) : ℂ) * (w u : ℂ) * i.2 (u : ZMod i.1)

private theorem regroup {U x A B : ℕ} (hB : B ≤ x) (w a b : ℕ → ℝ)
    (hw : ∀ u ∈ Finset.Icc 1 x, w u =
      ∑ m ∈ Finset.Ioc U x, ∑ n ∈ Finset.Ioc U x, if m*n = u then a m*b n else 0)
    (i : Packet) :
    (∑ u ∈ Finset.Ioc A B, reciprocal w i u) =
      SieveBilinear.window (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) U x A B i := by
  calc
    _ = ∑ u ∈ Finset.Ioc A B, ∑ m ∈ Finset.Ioc U x, ∑ n ∈ Finset.Ioc U x,
        if m*n = u then SieveBilinear.weight (fun n => (a n : ℂ)) i m *
          SieveBilinear.weight (fun n => (b n : ℂ)) i n else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hu
      rw [reciprocal, hw u (Finset.mem_Icc.mpr ⟨by omega, hh.trans hB⟩),
        Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : m*n = u
      · subst u
        rw [if_pos rfl, if_pos rfl, SieveBilinear.weight, SieveBilinear.weight,
          Complex.ofReal_mul, Nat.cast_mul, mul_inv, Complex.ofReal_mul, Nat.cast_mul, map_mul]
        ring
      · simp [h]
    _ = _ := by
      rw [SieveBilinear.window, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_ite_eq]

private theorem log_le {x l : ℕ} (hx : 0 < x) (hl : x ≤ 2^l) :
    Real.log (x : ℝ) ≤ (l : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  calc
    _ ≤ Real.log ((2 : ℝ)^l) := Real.log_le_log (Nat.cast_pos.mpr hx) (by exact_mod_cast hl)
    _ = (l : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (l : ℝ) * 1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := mul_one _

private theorem energy_le {U x l : ℕ} {H : ℝ} (hlog : Real.log (x : ℝ) ≤ l)
    (a : ℕ → ℝ) (ha : ∀ n ∈ Finset.Ioc U x, |a n| ≤ H) :
    SieveBilinear.energy U x (fun n => (a n : ℂ)) ≤ H^2 * ((l : ℝ) + 1) := by
  unfold SieveBilinear.energy
  calc
    _ ≤ ∑ n ∈ Finset.Ioc U x, (n : ℝ)⁻¹ * H^2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha n hn) _) (by positivity)
    _ = H^2 * ∑ n ∈ Finset.Ioc U x, (n : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((SieveBilinear.harmonic U x).trans (by linarith)) (sq_nonneg _)

/-- The reciprocal Gram bound transfers to the unweighted box with one factor of the cutoff. -/
theorem bound {x Q l : ℕ} (hx : 0 < x) (hQ : 0 < Q) (hl : x ≤ 2^l)
    {H : ℝ} (hH : 0 ≤ H) (w a b : ℕ → ℝ)
    (ha : ∀ n ∈ Finset.Ioc (Q^4) x, |a n| ≤ H ∧ |b n| ≤ H)
    (hw : ∀ u ∈ Finset.Icc 1 x, w u =
      ∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x, if m*n = u then a m*b n else 0) :
    (∑ i ∈ packets Q Q (fun _ => False), ‖SievePrimitive.sum (Finset.Icc 1 x) w i‖) ≤
      6 * H^2 * (x : ℝ) * ((l : ℝ) + 1)^3 := by
  let L : ℝ := (l : ℝ) + 1
  let P := packets Q Q (fun _ => False)
  let B : ℝ := 6 * H^2 * L^3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hBudget : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hH _)) (pow_nonneg hL _)
  have hLog := log_le hx hl
  have hGram : SieveBilinear.H (Q^4) x Q ≤ 3 * L := by
    have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    unfold SieveBilinear.H
    rw [Nat.cast_pow, show (Q : ℝ)^2 * (((Q : ℝ)^4)⁻¹ * (2*(Q : ℝ)^2)) = 2 by
      field_simp [hQ'.ne']]
    dsimp [L]
    have hn : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    linarith
  have hsum (A B' : ℕ) (hAB : A ≤ B') (hBx : B' ≤ x) :
      (∑ i ∈ P, ‖∑ u ∈ Finset.Ioc A B', reciprocal w i u‖) ≤ B := by
    simp_rw [regroup hBx w a b hw]
    refine (SieveBilinear.bound (pow_pos hQ _) hx hl Q Q (fun _ => False)
      (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) hAB).trans ?_
    have henergy := add_le_add (energy_le hLog a (fun n hn => (ha n hn).1))
      (energy_le hLog b (fun n hn => (ha n hn).2))
    have hnonneg : 0 ≤ SieveBilinear.energy (Q^4) x (fun n => (a n : ℂ)) +
        SieveBilinear.energy (Q^4) x (fun n => (b n : ℂ)) := by
      unfold SieveBilinear.energy
      positivity
    change L * _ ≤ B
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hGram henergy hnonneg (by positivity)) hL).trans_eq ?_
    dsimp [B]
    ring
  have hI : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hclear (i : Packet) :
      SievePrimitive.sum (Finset.Icc 1 x) w i =
        ∑ u ∈ Finset.Ioc 0 x, ((u : ℝ) : ℂ) * reciprocal w i u := by
    rw [SievePrimitive.sum, hI]
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hu).1
    have hcancel : ((u : ℝ) : ℂ) * (↑((u : ℝ)⁻¹) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hu0.ne', Complex.ofReal_one]
    rw [reciprocal, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  simp_rw [hclear]
  refine (SieveInterval.mean P (reciprocal w) (fun u => (u : ℝ)) hBudget
    (Nat.cast_nonneg x) (fun u hu => ⟨Nat.cast_nonneg u, Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2⟩)
    ?_ (fun A B' _ hAB hBx => hsum A B' hAB.le hBx)).trans_eq ?_
  · intro u v _ _ huv _ _
    exact (min_le_left _ _).trans (Nat.cast_le.mpr huv)
  · dsimp [B, L]
    ring

end BPSW.BoxGram

#check @BPSW.BoxGram.bound
#print axioms BPSW.BoxGram.bound
