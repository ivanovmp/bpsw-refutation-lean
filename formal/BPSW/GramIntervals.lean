import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.GramIntervals

theorem card_diameter (E : Finset ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(x:ℝ)-y| ≤ R) :
    (E.card:ℝ) ≤ R+1 := by
  by_cases he : E.Nonempty
  · let a := E.min' he
    let b := E.max' he
    have ha : a ∈ E := Finset.min'_mem E he
    have hb : b ∈ E := Finset.max'_mem E he
    have hab : a ≤ b := Finset.min'_le E _ hb
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have hba := hdiam b hb a ha
    rw [abs_of_nonneg (sub_nonneg.mpr hab')] at hba
    have hsub : E ⊆ Finset.Icc a b := fun z hz =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le E _ hz, Finset.le_max' E _ hz⟩
    have hcard : ((Finset.Icc a b).card:ℤ) = b+1-a :=
      Int.card_Icc_of_le a b (by omega)
    calc
      _ ≤ ((Finset.Icc a b).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (b:ℝ)+1-a := by exact_mod_cast hcard
      _ ≤ _ := by linarith only [hba]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    linarith only [hR]

/-- Partition from the least element using buckets of width `d/2`.
Each fiber has the required doubled diameter even when `d` is odd. -/
theorem bound {d : ℕ} (hd : 2 ≤ d) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (E : Finset ℤ) (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(x:ℝ)-y| ≤ R) (f : ℤ → ℝ)
    (h : ∀ T : Finset ℤ, T ⊆ E → (∀ x ∈ T, ∀ y ∈ T, 2*|x-y| ≤ (d:ℤ)) →
      (∑ x ∈ T, f x) ≤ B) :
    (∑ x ∈ E, f x) ≤ (1+2*R/(d:ℝ))*B := by
  have hd₀ : 0 < d := by omega
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd₀
  by_cases he : E.Nonempty
  · let a := E.min' he
    let b := E.max' he
    let n (x : ℤ) := (x-a).toNat
    let key (x : ℤ) := 2*n x/d
    let K := Finset.range (key b+1)
    have ha : a ∈ E := Finset.min'_mem E he
    have hb : b ∈ E := Finset.max'_mem E he
    have hn (x : ℤ) (hx : x ∈ E) : (n x:ℤ) = x-a :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le E _ hx))
    have hm : Set.MapsTo key E K := by
      intro x hx
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_left
      have hxb := Finset.le_max' E _ hx
      have hl : (n x:ℤ) ≤ (n b:ℤ) := by rw [hn x hx, hn b hb]; omega
      exact_mod_cast hl
    have hwindow (x : ℤ) : key x*d ≤ 2*n x ∧ 2*n x < key x*d+d := by
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      have hr := Nat.mod_lt (2*n x) hd₀
      have hs := Nat.mod_add_div (2*n x) d
      change (2*n x)%d + d*key x = 2*n x at hs
      rw [Nat.mul_comm d (key x)] at hs
      omega
    have hw (x : ℤ) (hx : x ∈ E) :
        (key x:ℤ)*(d:ℤ) ≤ 2*(x-a) ∧ 2*(x-a) < (key x:ℤ)*(d:ℤ)+d := by
      rw [← hn x hx]
      exact_mod_cast hwindow x
    have hsmall (k : ℕ) (x y : ℤ) (hx : x ∈ E.filter fun z => key z = k)
        (hy : y ∈ E.filter fun z => key z = k) : 2*|x-y| ≤ (d:ℤ) := by
      obtain ⟨hx, hkx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hky⟩ := Finset.mem_filter.mp hy
      have hxw := hw x hx
      have hyw := hw y hy
      rw [hkx] at hxw
      rw [hky] at hyw
      rw [← abs_of_nonneg (show (0:ℤ) ≤ 2 by decide), ← abs_mul, abs_le]
      omega
    have hnb : (n b:ℝ) ≤ R := by
      have heq : (n b:ℝ) = (b:ℝ)-a := by exact_mod_cast hn b hb
      have hab : (a:ℝ) ≤ b := by exact_mod_cast Finset.min'_le E _ hb
      simpa only [heq, abs_of_nonneg (sub_nonneg.mpr hab)] using hdiam b hb a ha
    have hkey : (key b:ℝ) ≤ 2*R/(d:ℝ) := by
      apply (le_div_iff₀ hdR).mpr
      have hh : (key b:ℝ)*(d:ℝ) ≤ 2*(n b:ℝ) := by exact_mod_cast (hwindow b).1
      exact hh.trans (mul_le_mul_of_nonneg_left hnb zero_le_two)
    have hcard : (K.card:ℝ) ≤ 1+2*R/(d:ℝ) := by
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      linarith only [hkey]
    calc
      _ = ∑ k ∈ K, ∑ x ∈ E.filter (fun x => key x = k), f x :=
        (Finset.sum_fiberwise_of_maps_to hm f).symm
      _ ≤ ∑ _k ∈ K, B := Finset.sum_le_sum fun k _ =>
        h _ (Finset.filter_subset _ _) fun x hx y hy => hsmall k x y hx hy
      _ = (K.card:ℝ)*B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hR) hdR.le)) hB

end BPSW.GramIntervals

#check @BPSW.GramIntervals.card_diameter
#print axioms BPSW.GramIntervals.card_diameter
#check @BPSW.GramIntervals.bound
#print axioms BPSW.GramIntervals.bound
