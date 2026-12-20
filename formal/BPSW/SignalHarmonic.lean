import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.SignalHarmonic

private theorem compare {X : ℕ} (S : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ r ∈ S, d r ∈ Finset.Icc 1 X) (hi : Set.InjOn d (S : Set ℕ)) :
    (∑ r ∈ S, 1/(d r:ℝ)) ≤ 1 + Real.log X := by
  have hs : S.image d ⊆ Finset.Icc 1 X := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    exact hd r hr
  calc
    _ = ∑ k ∈ S.image d, 1/(k:ℝ) := by rw [Finset.sum_image hi]
    _ ≤ ∑ k ∈ Finset.Icc 1 X, 1/(k:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => div_nonneg zero_le_one (Nat.cast_nonneg k))
    _ = (harmonic X : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [one_div, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log X

theorem bound {E : Finset ℕ} {n X : ℕ}
    (hE : E ⊆ Finset.Icc 1 X) (hn : n ∈ E) :
    (∑ r ∈ E, 1 / |(n:ℝ)-(r:ℝ)|) ≤ 2*(1+Real.log X) := by
  let S := E.filter (fun r => r < n)
  let T := E.filter (fun r => n < r)
  let w (r : ℕ) : ℝ := 1 / |(n:ℝ)-(r:ℝ)|
  have hnX := (Finset.mem_Icc.mp (hE hn)).2
  have hs (r : ℕ) (hr : r ∈ S) : r < n := (Finset.mem_filter.mp hr).2
  have ht (r : ℕ) (hr : r ∈ T) : n < r := (Finset.mem_filter.mp hr).2
  have hS : (∑ r ∈ S, w r) ≤ 1 + Real.log X := by
    calc
      _ = ∑ r ∈ S, 1/((n-r:ℕ):ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hle : r ≤ n := (hs r hr).le
        have hre : (r:ℝ) ≤ n := by exact_mod_cast hle
        simp only [w, abs_of_nonneg (sub_nonneg.mpr hre), Nat.cast_sub hle]
      _ ≤ _ := by
        refine compare S (fun r => n-r) ?_ ?_
        · intro r hr
          have := hs r hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb he
          have h₁ := hs a ha
          have h₂ := hs b hb
          change n-a = n-b at he
          omega
  have hT : (∑ r ∈ T, w r) ≤ 1 + Real.log X := by
    calc
      _ = ∑ r ∈ T, 1/((r-n:ℕ):ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hle : n ≤ r := (ht r hr).le
        have hre : (n:ℝ) ≤ r := by exact_mod_cast hle
        simp only [w, abs_of_nonpos (sub_nonpos.mpr hre), neg_sub, Nat.cast_sub hle]
      _ ≤ _ := by
        refine compare T (fun r => r-n) ?_ ?_
        · intro r hr
          have hrE := (Finset.mem_filter.mp hr).1
          have hrX := (Finset.mem_Icc.mp (hE hrE)).2
          have := ht r hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb he
          have h₁ := ht a ha
          have h₂ := ht b hb
          change a-n = b-n at he
          omega
  have hsplit : (∑ r ∈ S, w r) + (∑ r ∈ T, w r) = ∑ r ∈ E, w r := by
    simp only [S, T, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases lt_trichotomy r n with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [w]
    · simp [h, not_lt_of_ge h.le]
  change (∑ r ∈ E, w r) ≤ _
  rw [← hsplit]
  linarith only [hS, hT]

end BPSW.SignalHarmonic

#check @BPSW.SignalHarmonic.bound
#print axioms BPSW.SignalHarmonic.bound