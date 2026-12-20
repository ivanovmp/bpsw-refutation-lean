import BPSW.MasterResidual
import Mathlib.Tactic.FieldSimp

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MasterUpper

open BPSW.MasterEnergy BPSW.MasterDiagonal BPSW.MasterResidual

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The arithmetic and weight bounds for the finite form of the master
moment estimate. -/
structure MomentData (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (X z j L : ℕ) (H : ℝ) : Prop where
  injective : Function.Injective b
  prime : ∀ i, (b i).Prime
  label_le : ∀ i, b i ≤ X
  two_le : 2 ≤ z
  power_le : X ^ j ≤ z ^ L
  squarefree : ∀ W ∈ S, Squarefree W
  large_factors : ∀ W ∈ S, ∀ p : ℕ, p.Prime → p ∣ W → z ≤ p
  weight_nonneg : ∀ W ∈ S, 0 ≤ w W
  bound_nonneg : 0 ≤ H
  weight_le : ∀ W ∈ S, w W * (W.totient : ℝ) ≤ H

/-- The weighted, normalized collision estimate before applying the
character moment identity. -/
theorem weighted_normalizedCollision_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    {X z j L : ℕ} {H : ℝ} (h : MomentData S b w X z j L H) :
    (∑ W ∈ S, w W * (W.totient : ℝ) *
      ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ)) /
        (Fintype.card ι : ℝ) ^ (2 * j)) ≤
      (∑ W ∈ S, w W * (W.totient : ℝ)) * (j.factorial : ℝ) /
        (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H := by
  let c : ℝ := Fintype.card ι
  let t (W : ℕ) : ℝ := w W * (W.totient : ℝ)
  let d : ℝ := ∑ W ∈ S, t W
  have hc : 0 < c := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos
  have hD : 0 ≤ d :=
    Finset.sum_nonneg fun W hW => mul_nonneg (h.weight_nonneg W hW) (Nat.cast_nonneg _)
  have hDiag : (diagonalCount b j : ℝ) ≤ c ^ j * (j.factorial : ℝ) := by
    change (diagonalCount b j : ℝ) ≤ (Fintype.card ι : ℝ) ^ j * (j.factorial : ℝ)
    exact_mod_cast diagonalCount_le_card_pow_mul_factorial b h.injective h.prime j
  have hResidual :=
    weighted_residualCount_le S b w h.two_le h.power_le h.label_le h.squarefree
      h.large_factors h.bound_nonneg h.weight_le
  have hSum :
      (∑ W ∈ S, t W * ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ))) ≤
        d * (c ^ j * (j.factorial : ℝ)) + c ^ (2 * j) * 2 ^ L * H := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hDiag hD) hResidual
  change (∑ W ∈ S, t W * ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ)) /
    c ^ (2 * j)) ≤ d * (j.factorial : ℝ) / c ^ j + 2 ^ L * H
  rw [← Finset.sum_div]
  calc
    _ ≤ (d * (c ^ j * (j.factorial : ℝ)) + c ^ (2 * j) * 2 ^ L * H) /
        c ^ (2 * j) := div_le_div_of_nonneg_right hSum (pow_nonneg hc.le _)
    _ = _ := by
      rw [two_mul, pow_add]
      field_simp [hc.ne']

/-- Finite weighted upper bound for the average-character moments, with
one term for equal integer products and one term for nonzero differences. -/
theorem weighted_unit_normalized_even_moment_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (b' : ∀ W : ↥S, ι → (ZMod W.val)ˣ)
    (hb' : ∀ W : ↥S, ∀ i, ((b' W i : (ZMod W.val)ˣ) : ZMod W.val) = (b i : ZMod W.val))
    {X z j L : ℕ} {H : ℝ} (h : MomentData S b w X z j L H) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
    (∑ W : ↥S, w W.val * ∑ χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ,
        (‖characterSum (b' W) χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)) ≤
      (∑ W ∈ S, w W * (W.totient : ℝ)) * (j.factorial : ℝ) /
        (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H := by
  letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
  have hTerm (W : ↥S) :
      w W.val * (∑ χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ,
        (‖characterSum (b' W) χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)) =
      w W.val * (W.val.totient : ℝ) * ((diagonalCount b j : ℝ) +
        (residualCount b W.val j : ℝ)) / (Fintype.card ι : ℝ) ^ (2 * j) := by
    rw [unit_normalized_even_moment_eq_collisionCount,
      collisionCount_eq_diagonalCount_add_residualCount b (b' W) (hb' W),
      Nat.cast_add, ← mul_div_assoc, mul_assoc (w W.val)]
  calc
    _ = ∑ W : ↥S, w W.val * (W.val.totient : ℝ) *
        ((diagonalCount b j : ℝ) + (residualCount b W.val j : ℝ)) /
          (Fintype.card ι : ℝ) ^ (2 * j) := Finset.sum_congr rfl fun W _ => hTerm W
    _ ≤ _ := by
      rw [Finset.sum_coe_sort S (fun W => w W * (W.totient : ℝ) *
        ((diagonalCount b j : ℝ) + (residualCount b W j : ℝ)) /
          (Fintype.card ι : ℝ) ^ (2 * j))]
      exact weighted_normalizedCollision_le S b w h

/-- Finite weighted count of characters whose average has norm at least one half. -/
theorem weighted_card_unit_largeCharacters_half_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    (b' : ∀ W : ↥S, ι → (ZMod W.val)ˣ)
    (hb' : ∀ W : ↥S, ∀ i, ((b' W i : (ZMod W.val)ˣ) : ZMod W.val) = (b i : ZMod W.val))
    {X z j L : ℕ} {H : ℝ} (h : MomentData S b w X z j L H) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
    (∑ W : ↥S, w W.val * ((Finset.univ.filter
      fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card : ℝ)) ≤
      (2 : ℝ) ^ (2 * j) * ((∑ W ∈ S, w W * (W.totient : ℝ)) * (j.factorial : ℝ) /
        (Fintype.card ι : ℝ) ^ j + (2 : ℝ) ^ L * H) := by
  letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(h.squarefree W.val W.property).ne_zero⟩
  let moment (W : ↥S) : ℝ := ∑ χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ,
    (‖characterSum (b' W) χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)
  have hBound (W : ↥S) :
      ((Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum (b' W) χ‖).card : ℝ) ≤
          (2 : ℝ) ^ (2 * j) * moment W := by
    dsimp only [moment]
    rw [unit_normalized_even_moment_eq_collisionCount]
    exact card_unit_largeCharacters_half_le (b' W) j
  calc
    _ ≤ ∑ W : ↥S, w W.val * ((2 : ℝ) ^ (2 * j) * moment W) :=
      Finset.sum_le_sum fun W _ =>
        mul_le_mul_of_nonneg_left (hBound W) (h.weight_nonneg W.val W.property)
    _ = (2 : ℝ) ^ (2 * j) * ∑ W : ↥S, w W.val * moment W := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun W _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weighted_unit_normalized_even_moment_le S b w b' hb' h) (by positivity)

end BPSW.MasterUpper

#check @BPSW.MasterUpper.weighted_normalizedCollision_le
#check @BPSW.MasterUpper.weighted_unit_normalized_even_moment_le
#check @BPSW.MasterUpper.weighted_card_unit_largeCharacters_half_le
#print axioms BPSW.MasterUpper.weighted_normalizedCollision_le
#print axioms BPSW.MasterUpper.weighted_unit_normalized_even_moment_le
#print axioms BPSW.MasterUpper.weighted_card_unit_largeCharacters_half_le
