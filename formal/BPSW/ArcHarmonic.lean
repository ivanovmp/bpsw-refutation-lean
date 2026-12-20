import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.ArcHarmonic

private theorem compare {M : ℕ} (S : Finset (ZMod M))
    (d : ZMod M → ℕ) (w : ZMod M → ℝ)
    (hd : ∀ j ∈ S, d j ∈ Finset.Icc 1 M) (hi : Set.InjOn d (S : Set (ZMod M)))
    (hw : ∀ j ∈ S, w j ≤ 1/(d j : ℝ)) :
    (∑ j ∈ S, w j) ≤ 1 + Real.log (M:ℝ) := by
  have hh : (∑ n ∈ Finset.Icc 1 M, (1:ℝ)/(n:ℝ)) = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [one_div, Rat.cast_inv, Rat.cast_natCast]
  have hs : S.image d ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact hd j hj
  calc
    _ ≤ ∑ j ∈ S, (1:ℝ)/(d j : ℝ) := Finset.sum_le_sum hw
    _ = ∑ n ∈ S.image d, (1:ℝ)/(n:ℝ) := by rw [Finset.sum_image hi]
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (1:ℝ)/(n:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
    _ = _ := hh
    _ ≤ _ := harmonic_le_one_add_log M

theorem bound {M : ℕ} [NeZero M] (a : ℝ) (ha0 : 0 ≤ a) (haM : a < (M:ℝ)) :
    (∑ j : ZMod M, (1:ℝ)/(1+|a-(j.val:ℝ)|)) ≤ 2*(1+Real.log (M:ℝ)) := by
  let k := ⌊a⌋₊
  let S : Finset (ZMod M) := Finset.univ.filter (fun j => (j.val:ℝ) ≤ a)
  let T : Finset (ZMod M) := Finset.univ.filter (fun j => a < (j.val:ℝ))
  let w (j : ZMod M) : ℝ := 1/(1+|a-(j.val:ℝ)|)
  have hk : (k:ℝ) ≤ a := Nat.floor_le ha0
  have hkM : k < M := by exact_mod_cast hk.trans_lt haM
  have hak : a < (k:ℝ)+1 := Nat.lt_floor_add_one a
  have hSl (j : ZMod M) (hj : j ∈ S) : (j.val:ℝ) ≤ a := (Finset.mem_filter.mp hj).2
  have hTl (j : ZMod M) (hj : j ∈ T) : a < (j.val:ℝ) := (Finset.mem_filter.mp hj).2
  have hSn (j : ZMod M) (hj : j ∈ S) : j.val ≤ k := (Nat.le_floor_iff ha0).mpr (hSl j hj)
  have hTn (j : ZMod M) (hj : j ∈ T) : k < j.val := by exact_mod_cast hk.trans_lt (hTl j hj)
  have hS : (∑ j ∈ S, w j) ≤ 1 + Real.log (M:ℝ) := by
    refine compare S (fun j => k-j.val+1) w ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj j' hj' he
      apply ZMod.val_injective M
      have h₁ := hSn j hj
      have h₂ := hSn j' hj'
      change k-j.val+1 = k-j'.val+1 at he
      omega
    · intro j hj
      have h₁ := hSn j hj
      have hj' := hSl j hj
      unfold w
      rw [abs_of_nonneg (sub_nonneg.mpr hj')]
      apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k-j.val+1 by omega))
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h₁]
      linarith only [hk]
  have hT : (∑ j ∈ T, w j) ≤ 1 + Real.log (M:ℝ) := by
    refine compare T (fun j => j.val-k) w ?_ ?_ ?_
    · intro j hj
      have h₁ := hTn j hj
      have h₂ := ZMod.val_lt j
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj j' hj' he
      apply ZMod.val_injective M
      have h₁ := hTn j hj
      have h₂ := hTn j' hj'
      change j.val-k = j'.val-k at he
      omega
    · intro j hj
      have h₁ := hTn j hj
      have hj' := hTl j hj
      unfold w
      rw [abs_of_nonpos (sub_nonpos.mpr hj'.le)]
      apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < j.val-k by omega))
      rw [Nat.cast_sub h₁.le]
      linarith only [hak]
  have he : (∑ j ∈ S, w j) + (∑ j ∈ T, w j) = ∑ j : ZMod M, w j := by
    simpa only [S, T, not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ZMod M => (j.val:ℝ) ≤ a) w
  change (∑ j : ZMod M, w j) ≤ _
  rw [← he]
  linarith only [hS, hT]

end BPSW.ArcHarmonic

#check @BPSW.ArcHarmonic.bound
#print axioms BPSW.ArcHarmonic.bound
