import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.SieveSquares

/-- The tags whose two neighbors contribute a square above the cutoff. -/
noncomputable def bad (T : Finset ℕ) (z : ℕ) : Finset ℕ :=
  T.filter fun a => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ a ^ 2 - 1

private theorem dvd_neighbor {a p : ℕ} (ha : 1 < a) (hp : p.Prime) (hp₂ : 2 < p)
    (h : p ^ 2 ∣ a ^ 2 - 1) : p ^ 2 ∣ a - 1 ∨ p ^ 2 ∣ a + 1 := by
  have he : a - 1 + 1 = a := by omega
  have hFact : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    calc
      _ = ((a - 1) + 1) ^ 2 - 1 := by rw [he]
      _ = (a - 1) * ((a - 1) + 1 + 1) := by
        have hPoly : ((a - 1) + 1) ^ 2 = (a - 1) * ((a - 1) + 1 + 1) + 1 := by ring
        rw [hPoly, Nat.add_sub_cancel]
      _ = _ := by rw [he]
  rw [hFact] at h
  by_cases hLeft : p ∣ a - 1
  · have hRight : ¬p ∣ a + 1 := by
      intro hd
      have hTwo := Nat.dvd_sub hd hLeft
      rw [show a + 1 - (a - 1) = 2 by omega] at hTwo
      exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hTwo)
    exact Or.inl ((hp.coprime_pow_of_not_dvd hRight).symm.dvd_of_dvd_mul_right h)
  · exact Or.inr ((hp.coprime_pow_of_not_dvd hLeft).symm.dvd_of_dvd_mul_left h)

private theorem card_multiples (T : Finset ℕ) (f : ℕ → ℕ) (N d : ℕ) (hd : 0 < d)
    (hInj : Set.InjOn f (↑T : Set ℕ)) (h : ∀ a ∈ T, 0 < f a ∧ f a ≤ N) :
    (T.filter fun a => d ∣ f a).card ≤ N / d := by
  have hCount : (T.filter fun a => d ∣ f a).card ≤ (Finset.range (N / d)).card := by
    apply Finset.card_le_card_of_injOn (fun a => f a / d - 1)
    · intro a ha
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      have hPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hLe : f a / d ≤ N / d := Nat.div_le_div_right (h a haT).2
      exact Finset.mem_range.mpr (by change f a / d - 1 < N / d; omega)
    · intro a ha b hb heq
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hbDvd⟩ := Finset.mem_filter.mp hb
      have haPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hbPos : 0 < f b / d := Nat.div_pos (Nat.le_of_dvd (h b hbT).1 hbDvd) hd
      have hDiv : f a / d = f b / d := by
        change f a / d - 1 = f b / d - 1 at heq
        omega
      apply hInj haT hbT
      have hMul := congrArg (fun t => t * d) hDiv
      simpa only [Nat.div_mul_cancel haDvd, Nat.div_mul_cancel hbDvd] using hMul
  simpa only [Finset.card_range] using hCount

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hxp : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hxp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

private theorem reciprocal_tail (z k : ℕ) (hz : 0 < z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z : ℝ) + i + 1) ^ 2) ≤
      1 / (z : ℝ) - 1 / ((z : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hPos : 0 < (z : ℝ) + k := by
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hPos]

/-- At most 2(Y+1)/z tags have a prime-square factor above z in a²−1. -/
theorem bound (T : Finset ℕ) (z Y : ℕ) (hz : 2 ≤ z)
    (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) :
    ((bad T z).card : ℝ) ≤ 2 * ((Y : ℝ) + 1) / z := by
  let k := Y + 1 - z
  let q (i : ℕ) := z + i + 1
  let band (i : ℕ) :=
    (T.filter fun a => q i ^ 2 ∣ a - 1) ∪ (T.filter fun a => q i ^ 2 ∣ a + 1)
  have hCover : bad T z ⊆ (Finset.range k).biUnion band := by
    intro a ha
    obtain ⟨haT, p, hPrime, hpz, hpDvd⟩ := Finset.mem_filter.mp ha
    obtain ⟨haOne, haY⟩ := hT a haT
    have hSide := dvd_neighbor haOne hPrime (lt_of_le_of_lt hz hpz) hpDvd
    have hP : p ≤ Y + 1 := by
      apply (le_self_pow₀ hPrime.one_lt.le (by decide : (2 : ℕ) ≠ 0)).trans
      rcases hSide with hMinus | hPlus
      · exact (Nat.le_of_dvd (by omega : 0 < a - 1) hMinus).trans (by omega)
      · exact (Nat.le_of_dvd (Nat.succ_pos a) hPlus).trans (by omega)
    let i := p - z - 1
    have hi : i ∈ Finset.range k := Finset.mem_range.mpr (by unfold i k; omega)
    have hq : q i = p := by unfold q i; omega
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr ?_⟩
    rw [hq]
    exact hSide.imp (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
  have hBand (i : ℕ) : (band i).card ≤ 2 * ((Y + 1) / q i ^ 2) := by
    have hq : 0 < q i ^ 2 := pow_pos (by unfold q; omega) _
    have hMinus := card_multiples T (fun a => a - 1) (Y + 1) (q i ^ 2) hq
      (by
        intro a ha b hb he
        have ha' := (hT a ha).1
        have hb' := (hT b hb).1
        change a - 1 = b - 1 at he
        omega)
      (fun a ha => by obtain ⟨h1, hY⟩ := hT a ha; omega)
    have hPlus := card_multiples T (fun a => a + 1) (Y + 1) (q i ^ 2) hq
      (fun _ _ _ _ he => Nat.add_right_cancel he)
      (fun a ha => ⟨Nat.succ_pos _, Nat.add_le_add_right (hT a ha).2 1⟩)
    simpa only [two_mul] using (Finset.card_union_le _ _).trans (Nat.add_le_add hMinus hPlus)
  have hCard : (bad T z).card ≤ ∑ i ∈ Finset.range k, 2 * ((Y + 1) / q i ^ 2) :=
    ((Finset.card_le_card hCover).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ => hBand i)
  have hz' : 0 < z := by omega
  calc
    _ ≤ ∑ i ∈ Finset.range k, (2 : ℝ) * (((Y + 1) / q i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hCard
    _ ≤ ∑ i ∈ Finset.range k, (2 * ((Y : ℝ) + 1)) * (1 / ((z : ℝ) + i + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hq : (0 : ℝ) < (q i : ℝ) ^ 2 := by
        have hp : (0 : ℝ) < q i := by exact_mod_cast (show 0 < q i by unfold q; omega)
        positivity
      have hd : (((Y + 1) / q i ^ 2 : ℕ) : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / (q i : ℝ) ^ 2 :=
        (le_div_iff₀ hq).mpr (by exact_mod_cast Nat.div_mul_le_self (Y + 1) (q i ^ 2))
      have hh := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [q, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_assoc, one_mul] using hh
    _ = (2 * ((Y : ℝ) + 1)) * ∑ i ∈ Finset.range k, 1 / ((z : ℝ) + i + 1) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← one_div]
      have hTail := (reciprocal_tail z k hz').trans
        (sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) / ((z : ℝ) + k)))
      exact mul_le_mul_of_nonneg_left hTail (by positivity)

end BPSW.SieveSquares

#check @BPSW.SieveSquares.bound
#print axioms BPSW.SieveSquares.bound
