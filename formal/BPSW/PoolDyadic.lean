import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.PoolDyadic

private theorem Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]

private theorem sum_mangoldt (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, vonMangoldt m) ≤ 6*(N : ℝ) := by
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  calc
    _ = Chebyshev.psi (N : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast, Icc_eq_Ioc]
    _ ≤ (Real.log 4 + 4)*(N : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : Real.log 4 + 4 ≤ (6 : ℝ)) (Nat.cast_nonneg _)

private theorem segment {H : ℕ} (hH : 0 < H) (k : ℕ) :
    (∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m / (m : ℝ)^k) ≤
      6*(↑(2*H : ℕ) : ℝ)/(H : ℝ)^k := by
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc
    _ ≤ ∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m / (H : ℝ)^k := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hHm : (H : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (pow_pos hH' _) (pow_le_pow_left₀ hH'.le hHm _)
    _ = (∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m) / (H : ℝ)^k := (Finset.sum_div ..).symm
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
        (sum_mangoldt _)) (by positivity)
      · intro m hm
        obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega,hu⟩
      · exact fun _ _ _ => vonMangoldt_nonneg

theorem first (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (2^n), vonMangoldt m / (m : ℝ)) ≤ 12*(n : ℝ) := by
  rw [Icc_eq_Ioc]
  induction n with
  | zero =>
    rw [pow_zero, ← Icc_eq_Ioc]
    simp
  | succ n ih =>
    rw [pow_succ', ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2^n))
      (show 2^n ≤ 2*2^n by omega)]
    have hBlock :
        (∑ m ∈ Finset.Ioc (2^n) (2*2^n), vonMangoldt m / (m : ℝ)) ≤ 12 := by
      have hh := segment (H := 2^n) (by positivity) 1
      simp only [pow_one] at hh
      refine hh.trans_eq ?_
      push_cast
      field_simp
      norm_num
    rw [Nat.cast_succ]
    linarith only [ih,hBlock]

private theorem segment_sq {H : ℕ} (hH : 0 < H) :
    (∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m / (m : ℝ)^2) ≤ 12/(H : ℝ) := by
  refine (segment hH 2).trans_eq ?_
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  push_cast
  field_simp
  norm_num

private theorem tail_aux (n : ℕ) {H X : ℕ} (hH : 0 < H) (hX : X ≤ H*2^n) :
    (∑ m ∈ Finset.Ioc H X, vonMangoldt m / (m : ℝ)^2) ≤ 24/(H : ℝ) := by
  induction n generalizing H X with
  | zero =>
    have hEmpty : Finset.Ioc H X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hmH,hmX⟩ := Finset.mem_Ioc.mp hm
      rw [pow_zero, mul_one] at hX
      omega
    rw [hEmpty, Finset.sum_empty]
    positivity
  | succ n ih =>
    have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    by_cases hCut : X ≤ 2*H
    · have hSubset : Finset.Ioc H X ⊆ Finset.Ioc H (2*H) := fun m hm =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2.trans hCut⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hSubset
        (fun _ _ _ => div_nonneg vonMangoldt_nonneg (sq_nonneg _))).trans (segment_sq hH)).trans
        (div_le_div_of_nonneg_right (by norm_num) hH'.le)
    · have hNext : X ≤ (2*H)*2^n := by
        simpa only [pow_succ', mul_left_comm, mul_assoc] using hX
      rw [← Finset.sum_Ioc_consecutive _ (show H ≤ 2*H by omega) (le_of_not_ge hCut)]
      calc
        _ ≤ 12/(H : ℝ) + 24/(↑(2*H : ℕ) : ℝ) :=
          add_le_add (segment_sq hH) (ih (by omega) hNext)
        _ = _ := by
          push_cast
          field_simp
          norm_num

theorem tail {H : ℕ} (h : 0 < H) (X : ℕ) :
    (∑ m ∈ Finset.Ioc H X, vonMangoldt m / (m : ℝ)^2) ≤ 24/(H : ℝ) := by
  apply tail_aux X h
  have h1 : (1 : ℕ) ≤ H := h
  exact (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^X) h1)

end BPSW.PoolDyadic

#check @BPSW.PoolDyadic.first
#check @BPSW.PoolDyadic.tail
#print axioms BPSW.PoolDyadic.first
#print axioms BPSW.PoolDyadic.tail
