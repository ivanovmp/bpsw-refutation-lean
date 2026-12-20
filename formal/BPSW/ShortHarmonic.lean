import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.ShortHarmonic

private noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

private theorem harmonic_mono {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h))
    (fun _ _ _ => by positivity)

private theorem harmonic_mul_succ_le (a b : ℕ) (ha : 0 < a) :
    harmonic (a * (b + 1)) ≤ harmonic a + harmonic b := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  induction b with
  | zero => simp [harmonic]
  | succ b ih =>
    have hPos : (0 : ℝ) < (a : ℝ) * ((b : ℝ) + 1) := by positivity
    have hBlock : (∑ i ∈ Finset.range a, 1 / (((a * (b + 1) + i : ℕ) : ℝ) + 1)) ≤
        1 / ((b : ℝ) + 1) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range a, 1 / ((a : ℝ) * ((b : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le hPos
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) i]
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    calc
      _ = harmonic (a * (b + 1)) +
          ∑ i ∈ Finset.range a, 1 / (((a * (b + 1) + i : ℕ) : ℝ) + 1) := by
        unfold harmonic
        rw [show a * (b.succ + 1) = a * (b + 1) + a from Nat.mul_succ a (b + 1),
          Finset.sum_range_add]
      _ ≤ harmonic a + harmonic b + 1 / ((b : ℝ) + 1) := add_le_add ih hBlock
      _ = _ := by rw [harmonic, harmonic, harmonic, Finset.sum_range_succ, add_assoc]

private theorem harmonic_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    harmonic (a * b) ≤ harmonic a + harmonic b := by
  have h := harmonic_mul_succ_le a (b - 1) ha
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hb)] at h
  exact h.trans (add_le_add le_rfl (harmonic_mono (Nat.sub_le b 1)))

private theorem harmonic_pos (v : ℕ) (hv : 0 < v) : 0 < harmonic v := by
  have h : harmonic 1 ≤ harmonic v := harmonic_mono (Nat.one_le_of_lt hv)
  have he : harmonic 1 = 1 := by simp [harmonic]
  exact zero_lt_one.trans_le (he ▸ h)

/-- Weighting by a second harmonic sum exposes integers with at most three
prime divisors in the high interval. -/
theorem bound (S : Finset ℕ) (y : ℕ) (hy : 1 ≤ y)
    (hs : ∀ p ∈ S, p.Prime ∧ y < p ∧ p ≤ (y + 1) ^ 2) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ 12 := by
  let v := y + 1
  let P := S ×ˢ Finset.range v
  let f (u : ℕ × ℕ) := u.1 * (u.2 + 1) - 1
  let w (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hv : 1 < v := by unfold v; omega
  have hPos (u : ℕ × ℕ) (hu : u ∈ P) : 0 < u.1 * (u.2 + 1) :=
    Nat.mul_pos (hs _ (Finset.mem_product.mp hu).1).1.pos (Nat.succ_pos _)
  have hf (u : ℕ × ℕ) (hu : u ∈ P) : f u + 1 = u.1 * (u.2 + 1) :=
    Nat.sub_add_cancel (Nat.one_le_of_lt (hPos u hu))
  have hMaps (u : ℕ × ℕ) (hu : u ∈ P) : f u ∈ Finset.range (v ^ 3) := by
    obtain ⟨hp, hi⟩ := Finset.mem_product.mp hu
    have hMul : u.1 * (u.2 + 1) ≤ v ^ 3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul (hs _ hp).2.2 (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    exact Finset.mem_range.mpr (by have he := hf u hu; omega)
  have hFiber (n : ℕ) (hn : n ∈ Finset.range (v ^ 3)) :
      (P.filter (fun u => f u = n)).card ≤ 3 := by
    let A := S.filter fun p => p ∣ n + 1
    have hA : A ⊆ (n + 1).primeFactors := by
      intro p hp
      obtain ⟨hpS, hpDvd⟩ := Finset.mem_filter.mp hp
      exact (hs p hpS).1.mem_primeFactors hpDvd (Nat.succ_ne_zero n)
    have hPow : v ^ A.card ≤ v ^ 3 := by
      calc
        _ = ∏ _p ∈ A, v := (Finset.prod_const v).symm
        _ ≤ ∏ p ∈ A, p := Finset.prod_le_prod' fun p hp =>
          Nat.succ_le_of_lt (hs p (Finset.mem_filter.mp hp).1).2.1
        _ ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n)
          ((Finset.prod_dvd_prod_of_subset _ _ _ hA).trans (Nat.prod_primeFactors_dvd _))
        _ ≤ _ := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
    have hSize : A.card ≤ 3 := by
      by_contra! hToo
      exact (not_le_of_gt (pow_lt_pow_right₀ hv hToo)) hPow
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) hSize
    · intro u hu
      obtain ⟨huP, huF⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp huP).1, ⟨u.2 + 1, (congrArg (· + 1) huF).symm.trans (hf u huP)⟩⟩
    · intro u hu u' hu' he
      obtain ⟨huP, huF⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu'P, hu'F⟩ := Finset.mem_filter.mp hu'
      have hMul : u.1 * (u.2 + 1) = u.1 * (u'.2 + 1) := by
        rw [← hf u huP, huF, he, ← hf u' hu'P, hu'F]
      exact Prod.ext he (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left
        (hs _ (Finset.mem_product.mp huP).1).1.pos hMul))
  have hWeighted : (∑ p ∈ S, 1 / (p : ℝ)) * harmonic v ≤ 3 * harmonic (v ^ 3) := by
    calc
      _ = ∑ u ∈ P, w (f u) := by
        unfold P harmonic
        rw [Finset.sum_mul, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hCast : (f (p, i) : ℝ) + 1 = (p : ℝ) * ((i : ℝ) + 1) := by
          exact_mod_cast hf (p, i) (Finset.mem_product.mpr ⟨hp, hi⟩)
        rw [show w (f (p, i)) = 1 / ((f (p, i) : ℝ) + 1) from rfl, hCast,
          one_div_mul_one_div]
      _ = ∑ n ∈ Finset.range (v ^ 3), ∑ u ∈ P with f u = n, w n :=
        (Finset.sum_fiberwise_of_maps_to' hMaps w).symm
      _ ≤ _ := by
        unfold harmonic
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFiber n hn)
          (by unfold w; positivity)
  have hCube : harmonic (v ^ 3) ≤ 3 * harmonic v := by
    have h2 := harmonic_mul_le v v (zero_lt_one.trans hv) (zero_lt_one.trans hv)
    have h3 := harmonic_mul_le (v * v) v (by positivity) (zero_lt_one.trans hv)
    rw [show v ^ 3 = (v * v) * v by ring]
    linarith only [h2, h3]
  have hH := harmonic_pos v (zero_lt_one.trans hv)
  have hFinal : (∑ p ∈ S, 1 / (p : ℝ)) * harmonic v ≤ 12 * harmonic v := by
    linarith only [hWeighted, hCube, hH]
  exact le_of_mul_le_mul_right hFinal hH

end BPSW.ShortHarmonic

#check @BPSW.ShortHarmonic.bound
#print axioms BPSW.ShortHarmonic.bound
