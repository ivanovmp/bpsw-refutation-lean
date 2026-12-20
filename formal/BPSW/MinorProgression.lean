import BPSW.MinorAxis
import BPSW.MinorHull
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorProgression

open MinorHull (interval node)
open MinorAxis (mid)

/-- Compare the normalized points of a congruence class with the midpoints
of the long mesh on the same interval. -/
theorem bound (H : ℕ → Prop) {U m R : ℕ} (hU : 0 < U) (hm : 0 < m) (hR : 0 < R)
    (r : ℤ) (hH : ∀ i : ℕ, H i ↔ (m:ℤ) ∣ (i:ℤ)-r)
    (L : ℝ → Prop) (hL : interval L) (hL' : ∀ a, L a → 1 ≤ a ∧ a ≤ 16) :
    |(((Finset.Icc U (16*U)).filter (fun i : ℕ => H i ∧ L ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter (fun j => L (mid R j))).card:ℝ)| ≤
      4+2*((U:ℝ)/m/R) := by
  let rem := (r % (m:ℤ)).toNat
  let index (k : ℕ) := m*k+rem
  let x : ℝ := (U:ℝ)/m
  let y : ℝ := (rem:ℝ)/m
  let A := (Finset.Icc U (16*U)).filter (fun i : ℕ => H i ∧ L ((i:ℝ)/U))
  let K := (Finset.range (16*U+1)).filter (fun k => L (node x y k))
  let B := (Finset.Ico R (16*R)).filter (fun j => L (mid R j))
  have hmZ : 0 < (m:ℤ) := by exact_mod_cast hm
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hx : 0 < x := div_pos hU' hm'
  have hremZ : (rem:ℤ) = r % (m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hremZlt : (rem:ℤ) < m := by
    rw [hremZ]
    exact Int.emod_lt_of_pos r hmZ
  have hoff : (m:ℤ) ∣ r-(rem:ℤ) := by
    refine ⟨r/(m:ℤ), ?_⟩
    rw [hremZ]
    linear_combination -(Int.emod_add_ediv_mul r (m:ℤ))
  have hshift (i : ℕ) : H i ↔ (m:ℤ) ∣ (i:ℤ)-(rem:ℤ) := by
    rw [hH]
    constructor
    · intro hi
      rw [show (i:ℤ)-(rem:ℤ) = ((i:ℤ)-r)+(r-(rem:ℤ)) by ring]
      exact dvd_add hi hoff
    · intro hi
      rw [show (i:ℤ)-r = ((i:ℤ)-(rem:ℤ))-(r-(rem:ℤ)) by ring]
      exact dvd_sub hi hoff
  have hindex_H (k : ℕ) : H (index k) := by
    apply (hshift (index k)).mpr
    refine ⟨k, ?_⟩
    simp only [index, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]
  have hindex_surj (i : ℕ) (hi : H i) : ∃ k : ℕ, index k = i := by
    obtain ⟨q, hq⟩ := (hshift i).mp hi
    have hq₀ : 0 ≤ q := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hmZ.le
      linarith only [hq, hmul, hremZlt, Int.natCast_nonneg i]
    refine ⟨q.toNat, ?_⟩
    have he : (index q.toNat:ℤ) = i := by
      simp only [index, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hq₀]
      linarith only [hq]
    exact_mod_cast he
  have hinj : Function.Injective index := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  have hnode (k : ℕ) : node x y k = (index k:ℝ)/U := by
    simp only [node, x, y, index, Nat.cast_add, Nat.cast_mul]
    rw [div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm (k:ℝ)]
  have hlegal (k : ℕ) (hk : L (node x y k)) : index k ∈ Finset.Icc U (16*U) := by
    obtain ⟨hl, hh⟩ := hL' _ hk
    rw [hnode, le_div_iff₀ hU', one_mul] at hl
    rw [hnode, div_le_iff₀ hU'] at hh
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hk_mem (k : ℕ) : k ∈ K ↔ L (node x y k) := by
    refine ⟨fun hk => (Finset.mem_filter.mp hk).2, fun hk => ?_⟩
    have hupper := (Finset.mem_Icc.mp (hlegal k hk)).2
    have he : k ≤ index k :=
      (Nat.le_mul_of_pos_left k hm).trans (by unfold index; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  have hb_mem (j : ℕ) : j ∈ B ↔ L (node R (1/2) j) := by
    refine ⟨fun hj => (Finset.mem_filter.mp hj).2, fun hj => ?_⟩
    obtain ⟨hl, hh⟩ := hL' _ hj
    rw [node, le_div_iff₀ hR', one_mul] at hl
    rw [node, div_le_iff₀ hR'] at hh
    have hlo : R < j+1 := by
      exact_mod_cast (show (R:ℝ) < (j:ℝ)+1 by linarith only [hl])
    have hup : j < 16*R := by
      exact_mod_cast (show (j:ℝ) < 16*(R:ℝ) by linarith only [hh])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hup⟩, hj⟩
  have himage : K.image index = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hkn := (hk_mem k).mp hk
      exact Finset.mem_filter.mpr ⟨hlegal k hkn, hindex_H k, by rwa [hnode] at hkn⟩
    · intro hi
      obtain ⟨_, hHi, hLi⟩ := Finset.mem_filter.mp hi
      obtain ⟨k, rfl⟩ := hindex_surj i hHi
      exact Finset.mem_image.mpr ⟨k, (hk_mem k).mpr (by rwa [hnode]), rfl⟩
  have hcard : K.card = A.card := by
    rw [← himage, Finset.card_image_of_injective _ hinj]
  have hy : y < 1 := (div_lt_iff₀ hm').mpr (by
    rw [one_mul]
    exact_mod_cast hremZlt)
  have hleft (a : ℝ) (ha : L a) : -1 ≤ x*a-y ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have ha₀ := zero_le_one.trans (hL' _ ha).1
    have hx₀ := mul_nonneg hx.le ha₀
    have hR₀ := mul_nonneg hR'.le ha₀
    exact ⟨by linarith only [hx₀, hy], by linarith only [hR₀]⟩
  have he := MinorHull.bound hL hx hR' hleft K B hk_mem hb_mem
    (fun _ => (1:ℝ)) 1 (by decide) (by intro i; norm_num) (by intro i; rfl)
  change |(A.card:ℝ)-x/R*(B.card:ℝ)| ≤ 4+2*(x/R)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_one, div_one, hcard] using he

end BPSW.MinorProgression

#check @BPSW.MinorProgression.bound
#print axioms BPSW.MinorProgression.bound
