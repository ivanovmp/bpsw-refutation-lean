import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient

set_option Elab.async false

open scoped BigOperators Classical ComplexConjugate

namespace BPSW.MasterEnergy

variable {ι G : Type*} [Fintype ι] [CommGroup G]

/-- The product of the labels in an ordered tuple, with repeated indices allowed. -/
def tupleProduct (b : ι → G) {j : ℕ} (u : Fin j → ι) : G := ∏ k, b (u k)

/-- The number of ordered pairs of tuples with the same product. Distinct
indices with equal labels count separately. -/
noncomputable def collisionCount (b : ι → G) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun uv : (Fin j → ι) × (Fin j → ι) =>
    tupleProduct b uv.1 = tupleProduct b uv.2).card

/-- The unnormalized sum of a character on the indexed family. -/
noncomputable def characterSum (b : ι → G) (χ : AddChar (Additive G) ℂ) : ℂ :=
  ∑ i, χ (Additive.ofMul (b i))

omit [Fintype ι] in
private theorem character_tupleProduct (b : ι → G) {j : ℕ} (u : Fin j → ι)
    (χ : AddChar (Additive G) ℂ) :
    χ (Additive.ofMul (tupleProduct b u)) = ∏ k, χ (Additive.ofMul (b (u k))) := by
  exact map_prod χ.toMonoidHom (fun k : Fin j => b (u k)) Finset.univ

private theorem characterSum_pow (b : ι → G) (j : ℕ) (χ : AddChar (Additive G) ℂ) :
    characterSum b χ ^ j = ∑ u : Fin j → ι, χ (Additive.ofMul (tupleProduct b u)) := by
  unfold characterSum
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← character_tupleProduct] using
    (Fintype.prod_sum (fun (_ : Fin j) (i : ι) => χ (Additive.ofMul (b i))))

variable [Fintype G]

private theorem character_moment_term (b : ι → G) (j : ℕ) (χ : AddChar (Additive G) ℂ) :
    (↑(‖characterSum b χ‖ ^ (2 * j)) : ℂ) =
      ∑ u : Fin j → ι, ∑ v : Fin j → ι,
        χ (Additive.ofMul (tupleProduct b u * (tupleProduct b v)⁻¹)) := by
  calc
    _ = characterSum b χ ^ j * conj (characterSum b χ ^ j) := by
      rw [Complex.mul_conj', norm_pow, ← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm j 2]
    _ = (∑ u : Fin j → ι, χ (Additive.ofMul (tupleProduct b u))) *
          (∑ v : Fin j → ι, χ (Additive.ofMul ((tupleProduct b v)⁻¹))) := by
      rw [characterSum_pow b j χ, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      change conj (χ (Additive.ofMul (tupleProduct b v))) =
        χ (-(Additive.ofMul (tupleProduct b v)))
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      exact (χ.map_add_eq_mul
        (Additive.ofMul (tupleProduct b u)) (Additive.ofMul ((tupleProduct b v)⁻¹))).symm

/-- The exact moment identity for indexed labels in any finite abelian group. -/
theorem sum_even_moment_eq_collisionCount (b : ι → G) (j : ℕ) :
    (∑ χ : AddChar (Additive G) ℂ, ‖characterSum b χ‖ ^ (2 * j)) =
      (Fintype.card G : ℝ) * (collisionCount b j : ℝ) := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ χ : AddChar (Additive G) ℂ, ‖characterSum b χ‖ ^ (2 * j)) =
    Complex.ofRealHom ((Fintype.card G : ℝ) * (collisionCount b j : ℝ))
  rw [map_sum, map_mul, map_natCast, map_natCast]
  simp_rw [Complex.ofRealHom_eq_coe, character_moment_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar (Additive G) ℂ))),
    AddChar.sum_apply_eq_ite]
  have hHit (u v : Fin j → ι) :
      Additive.ofMul (tupleProduct b u * (tupleProduct b v)⁻¹) = 0 ↔
        tupleProduct b u = tupleProduct b v := by
    change tupleProduct b u * (tupleProduct b v)⁻¹ = 1 ↔ _
    exact mul_inv_eq_one
  simp_rw [hHit, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
  rw [← Fintype.sum_prod_type (fun uv : (Fin j → ι) × (Fin j → ι) =>
    if tupleProduct b uv.1 = tupleProduct b uv.2 then (Fintype.card G : ℂ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, collisionCount, mul_comm]

/-- The characters whose sum has norm at least c. -/
noncomputable def largeCharacters (b : ι → G) (c : ℝ) :
    Finset (AddChar (Additive G) ℂ) :=
  Finset.univ.filter fun χ => c ≤ ‖characterSum b χ‖

/-- A nonnegative threshold bounds the number of large coefficients by
the even moment. The multiplied form also permits threshold zero. -/
theorem card_largeCharacters_mul_le_collisionCount (b : ι → G) (j : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    ((largeCharacters b c).card : ℝ) * c ^ (2 * j) ≤
      (Fintype.card G : ℝ) * (collisionCount b j : ℝ) := by
  rw [← sum_even_moment_eq_collisionCount b j, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ χ ∈ largeCharacters b c, ‖characterSum b χ‖ ^ (2 * j) := by
      apply Finset.sum_le_sum
      intro χ hχ
      exact pow_le_pow_left₀ hc (Finset.mem_filter.mp hχ).2 _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun χ _ _ =>
      pow_nonneg (norm_nonneg _) _)

/-- The exact even moment for characters on the units modulo a positive modulus. -/
theorem unit_sum_even_moment_eq_collisionCount {W : ℕ} [NeZero W]
    (b : ι → (ZMod W)ˣ) (j : ℕ) :
    (∑ χ : AddChar (Additive ((ZMod W)ˣ)) ℂ, ‖characterSum b χ‖ ^ (2 * j)) =
      (W.totient : ℝ) * (collisionCount b j : ℝ) := by
  rw [sum_even_moment_eq_collisionCount, ZMod.card_units_eq_totient]

/-- Dividing the unnormalized identity by the number of tuple pairs gives
the moment of the average in the paper. -/
theorem unit_normalized_even_moment_eq_collisionCount {W : ℕ} [NeZero W] [Nonempty ι]
    (b : ι → (ZMod W)ˣ) (j : ℕ) :
    (∑ χ : AddChar (Additive ((ZMod W)ˣ)) ℂ,
        (‖characterSum b χ‖ / (Fintype.card ι : ℝ)) ^ (2 * j)) =
      (W.totient : ℝ) * (collisionCount b j : ℝ) / (Fintype.card ι : ℝ) ^ (2 * j) := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, unit_sum_even_moment_eq_collisionCount]

/-- The number of characters whose average has norm at least one half is
bounded by the collision proportion times the totient and the moment factor. -/
theorem card_unit_largeCharacters_half_le {W : ℕ} [NeZero W] [Nonempty ι]
    (b : ι → (ZMod W)ˣ) (j : ℕ) :
    ((Finset.univ.filter fun χ : AddChar (Additive ((ZMod W)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b χ‖).card : ℝ) ≤
      (2 : ℝ) ^ (2 * j) *
        ((W.totient : ℝ) * (collisionCount b j : ℝ) / (Fintype.card ι : ℝ) ^ (2 * j)) := by
  have hCard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hSet : (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b χ‖) =
      largeCharacters b ((Fintype.card ι : ℝ) / 2) := by
    ext χ
    simp only [largeCharacters, Finset.mem_filter, Finset.mem_univ, true_and,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [mul_comm (2 : ℝ)]
  rw [hSet]
  have hHalf : 0 < (Fintype.card ι : ℝ) / 2 := div_pos hCard (by norm_num)
  have hBound := card_largeCharacters_mul_le_collisionCount b j hHalf.le
  rw [ZMod.card_units_eq_totient] at hBound
  calc
    _ ≤ (W.totient : ℝ) * (collisionCount b j : ℝ) / ((Fintype.card ι : ℝ) / 2) ^ (2 * j) :=
      (le_div_iff₀ (pow_pos hHalf _)).mpr hBound
    _ = _ := by rw [div_pow, div_div_eq_mul_div, mul_comm ((W.totient : ℝ) * _), mul_div_assoc]

end BPSW.MasterEnergy

#check @BPSW.MasterEnergy.sum_even_moment_eq_collisionCount
#check @BPSW.MasterEnergy.card_largeCharacters_mul_le_collisionCount
#check @BPSW.MasterEnergy.unit_sum_even_moment_eq_collisionCount
#check @BPSW.MasterEnergy.unit_normalized_even_moment_eq_collisionCount
#check @BPSW.MasterEnergy.card_unit_largeCharacters_half_le
#print axioms BPSW.MasterEnergy.sum_even_moment_eq_collisionCount
#print axioms BPSW.MasterEnergy.card_largeCharacters_mul_le_collisionCount
#print axioms BPSW.MasterEnergy.unit_sum_even_moment_eq_collisionCount
#print axioms BPSW.MasterEnergy.unit_normalized_even_moment_eq_collisionCount
#print axioms BPSW.MasterEnergy.card_unit_largeCharacters_half_le
