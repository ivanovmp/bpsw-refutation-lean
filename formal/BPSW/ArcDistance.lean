import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.ArcDistance

noncomputable def dist (Y : ℕ) (t : ℤ) : ℝ := abs (|(t:ℝ)| - Y)

private def gap (Y : ℕ) (t : ℤ) : ℕ := ((t.natAbs:ℤ)-(Y:ℤ)).natAbs

private theorem int_gap (Y : ℕ) (t : ℤ) : (gap Y t : ℤ) = abs (|t| - (Y:ℤ)) := by
  rw [gap, Int.natCast_natAbs, Int.natCast_natAbs]

private theorem cast_gap (Y : ℕ) (t : ℤ) : (gap Y t : ℝ) = dist Y t := by
  rw [← Int.cast_natCast (gap Y t), int_gap, Int.cast_abs, Int.cast_sub, Int.cast_abs,
    Int.cast_natCast, dist]

private theorem pair_card_le (a b : ℤ) : ({a,b} : Finset ℤ).card ≤ 2 := calc
  _ ≤ ({b} : Finset ℤ).card+1 := Finset.card_insert_le _ _
  _ = _ := by simp

private theorem card_fiber (S : Finset ℤ) (Y k : ℕ) :
    (S.filter (fun t => gap Y t = k)).card ≤ 4 := by
  let P : Finset ℤ := {(Y:ℤ)+(k:ℤ), (Y:ℤ)-(k:ℤ)}
  let T := P ∪ P.image (fun z => -z)
  have hc : P.card ≤ 2 := pair_card_le _ _
  have hs : S.filter (fun t => gap Y t = k) ⊆ T := by
    intro t ht
    have hg := congrArg (fun n : ℕ => (n:ℤ)) (Finset.mem_filter.mp ht).2
    rw [int_gap] at hg
    have hp : |t| ∈ P := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton]
      rcases abs_choice (|t|-(Y:ℤ)) with h | h <;> omega
    rcases abs_choice t with h | h
    · exact Finset.mem_union_left _ (h ▸ hp)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨|t|, hp, by rw [h, neg_neg]⟩)
  calc
    _ ≤ T.card := Finset.card_le_card hs
    _ ≤ P.card + (P.image (fun z => -z)).card := Finset.card_union_le _ _
    _ ≤ P.card + P.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 4 := Nat.add_le_add hc hc

theorem harmonic {Y J : ℕ} (hYJ : Y ≤ J) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), 1 / dist Y t) ≤ 4*(1+Real.log (J:ℝ)) := by
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let S := I.filter (fun t => gap Y t ≠ 0)
  let A := Finset.Icc 1 J
  let w (k : ℕ) : ℝ := 1/(k:ℝ)
  have he : (∑ t ∈ I, 1/dist Y t) = ∑ t ∈ S, w (gap Y t) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← cast_gap]
    by_cases h : gap Y t = 0 <;> simp [w,h]
  have hm (t : ℤ) (ht : t ∈ S) : gap Y t ∈ A := by
    obtain ⟨htI, hne⟩ := Finset.mem_filter.mp ht
    have htJ := abs_le.mpr (Finset.mem_Icc.mp htI)
    have hty : abs (|t| - (Y:ℤ)) ≤ (J:ℤ) := by
      rw [abs_le]
      have hYJ' : (Y:ℤ) ≤ J := Int.ofNat_le.mpr hYJ
      have h₀ := abs_nonneg t
      omega
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne,
      Int.ofNat_le.mp (by simpa only [int_gap] using hty)⟩
  have hh : (∑ k ∈ A, w k) ≤ 1 + Real.log (J:ℝ) := calc
    _ = (_root_.harmonic J : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [A, w, one_div, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log J
  change (∑ t ∈ I, 1/dist Y t) ≤ _
  rw [he, ← Finset.sum_fiberwise_of_maps_to' hm w]
  calc
    _ ≤ ∑ k ∈ A, 4*w k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber S Y k)
        (div_nonneg zero_le_one (Nat.cast_nonneg k))
    _ = 4*(∑ k ∈ A, w k) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)

theorem zeros (Y J : ℕ) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), if dist Y t = 0 then (1:ℝ) else 0) ≤ 2 := by
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let S := I.filter (fun t => dist Y t = 0)
  have hs : S ⊆ ({(Y:ℤ), -(Y:ℤ)} : Finset ℤ) := by
    intro t ht
    have hz := (Finset.mem_filter.mp ht).2
    have hGap : gap Y t = 0 := by
      rw [← cast_gap] at hz
      exact_mod_cast hz
    have hZ := int_gap Y t
    rw [hGap, Nat.cast_zero] at hZ
    have hAbs : |t| = (Y:ℤ) := sub_eq_zero.mp (abs_eq_zero.mp hZ.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_choice t with he | he <;> omega
  have hc := (Finset.card_le_card hs).trans (pair_card_le (Y:ℤ) (-(Y:ℤ)))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

theorem inside {Y J : ℕ} (hY : 1 ≤ Y) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), if |(t:ℝ)| ≤ Y then (1:ℝ) else 0) ≤ 3*(Y:ℝ) := by
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let S := I.filter (fun t : ℤ => |(t:ℝ)| ≤ (Y:ℝ))
  have hs : S ⊆ Finset.Icc (-(Y:ℤ)) (Y:ℤ) := by
    intro t ht
    have hz := (Finset.mem_filter.mp ht).2
    have hZ : |t| ≤ (Y:ℤ) := by exact_mod_cast hz
    exact Finset.mem_Icc.mpr (abs_le.mp hZ)
  have hc : S.card ≤ 3*Y := calc
    _ ≤ (Finset.Icc (-(Y:ℤ)) (Y:ℤ)).card := Finset.card_le_card hs
    _ = 2*Y+1 := by rw [Int.card_Icc]; omega
    _ ≤ _ := by omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (S.card:ℝ) ≤ 3*(Y:ℝ)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc

end BPSW.ArcDistance

#check @BPSW.ArcDistance.harmonic
#check @BPSW.ArcDistance.zeros
#check @BPSW.ArcDistance.inside
#print axioms BPSW.ArcDistance.harmonic
#print axioms BPSW.ArcDistance.zeros
#print axioms BPSW.ArcDistance.inside
