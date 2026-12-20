import BPSW.MasterEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MasterDiagonal

variable {ι : Type*}

/-- The natural-number product without reducing the labels modulo W. -/
def integerTupleProduct (b : ι → ℕ) {j : ℕ} (u : Fin j → ι) : ℕ :=
  ∏ k, b (u k)

variable [Fintype ι]

/-- The tuples with exactly the same integer product as u. -/
noncomputable def diagonalFiber (b : ι → ℕ) {j : ℕ} (u : Fin j → ι) : Finset (Fin j → ι) :=
  Finset.univ.filter fun v => integerTupleProduct b u = integerTupleProduct b v

/-- All pairs with equal integer products. -/
noncomputable def diagonalCount (b : ι → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun uv : (Fin j → ι) × (Fin j → ι) =>
    integerTupleProduct b uv.1 = integerTupleProduct b uv.2).card

/-- Each tuple is matched by at most j! tuples with the same product,
including when some prime labels repeat within the tuple. -/
theorem card_diagonalFiber_le_factorial (b : ι → ℕ) (hb : Function.Injective b)
    (hPrime : ∀ i, (b i).Prime) {j : ℕ} (u : Fin j → ι) :
    (diagonalFiber b u).card ≤ j.factorial := by
  let labels (v : Fin j → ι) := List.ofFn (fun k : Fin j => b (v k))
  have hProd (v : Fin j → ι) : (labels v).prod = integerTupleProduct b v :=
    List.prod_ofFn
  have hFactors (v : Fin j → ι) : (labels v).Perm (integerTupleProduct b v).primeFactorsList := by
    apply Nat.primeFactorsList_unique (hProd v)
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact hPrime (v k)
  have hInj : Function.Injective labels := by
    intro v w h
    have hab := List.ofFn_injective h
    exact funext fun k => hb (congrFun hab k)
  calc
    _ ≤ (labels u).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn labels _ hInj.injOn
      intro v hv
      have hEq : integerTupleProduct b u = integerTupleProduct b v :=
        (Finset.mem_filter.mp hv).2
      have hPerm : (labels v).Perm (labels u) :=
        (hFactors v).trans (hEq ▸ (hFactors u).symm)
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr hPerm)
    _ ≤ (labels u).permutations.length := List.toFinset_card_le _
    _ = _ := by simp only [List.length_permutations, labels, List.length_ofFn]

/-- The diagonal contribution to the product-collision count. -/
theorem diagonalCount_le_card_pow_mul_factorial (b : ι → ℕ) (hb : Function.Injective b)
    (hPrime : ∀ i, (b i).Prime) (j : ℕ) :
    diagonalCount b j ≤ (Fintype.card ι) ^ j * j.factorial := by
  let weight (uv : (Fin j → ι) × (Fin j → ι)) : ℕ :=
    if integerTupleProduct b uv.1 = integerTupleProduct b uv.2 then 1 else 0
  have hCount : diagonalCount b j = ∑ u : Fin j → ι, (diagonalFiber b u).card := by
    calc
      _ = ∑ uv, weight uv := by
        unfold diagonalCount weight
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      _ = ∑ u : Fin j → ι, ∑ v : Fin j → ι, weight (u, v) := Fintype.sum_prod_type weight
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        unfold diagonalFiber weight
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  rw [hCount]
  calc
    _ ≤ ∑ _u : Fin j → ι, j.factorial :=
      Finset.sum_le_sum (fun u _ => card_diagonalFiber_le_factorial b hb hPrime u)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_pi_const]

omit [Fintype ι] in
/-- Equality of products of unit residues is detected by divisibility of
the absolute difference of the corresponding integer products. -/
theorem unit_tupleProduct_eq_iff_dvd_natAbs_sub {W j : ℕ} (b : ι → ℕ)
    (b' : ι → (ZMod W)ˣ) (hb' : ∀ i, ((b' i : (ZMod W)ˣ) : ZMod W) = (b i : ZMod W))
    (u v : Fin j → ι) :
    MasterEnergy.tupleProduct b' u = MasterEnergy.tupleProduct b' v ↔
      W ∣ Int.natAbs ((integerTupleProduct b u : ℤ) - (integerTupleProduct b v : ℤ)) := by
  have hCast (w : Fin j → ι) :
      ((MasterEnergy.tupleProduct b' w : (ZMod W)ˣ) : ZMod W) =
        (integerTupleProduct b w : ZMod W) := by
    change Units.coeHom (ZMod W) (∏ k, b' (w k)) = (integerTupleProduct b w : ZMod W)
    rw [map_prod]
    simp only [Units.coeHom_apply, integerTupleProduct, Nat.cast_prod, hb']
  rw [← Units.val_inj, hCast u, hCast v, eq_comm, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

/-- The pairs with distinct integer products whose difference is a
multiple of W. -/
noncomputable def residualCount (b : ι → ℕ) (W j : ℕ) : ℕ :=
  (Finset.univ.filter fun uv : (Fin j → ι) × (Fin j → ι) =>
    integerTupleProduct b uv.1 ≠ integerTupleProduct b uv.2 ∧
      W ∣ Int.natAbs ((integerTupleProduct b uv.1 : ℤ) - (integerTupleProduct b uv.2 : ℤ))).card

/-- Partition the collision count into equal integer products and
nonzero differences divisible by W. -/
theorem collisionCount_eq_diagonalCount_add_residualCount {W : ℕ} (b : ι → ℕ)
    (b' : ι → (ZMod W)ˣ) (hb' : ∀ i, ((b' i : (ZMod W)ˣ) : ZMod W) = (b i : ZMod W))
    (j : ℕ) :
    MasterEnergy.collisionCount b' j = diagonalCount b j + residualCount b W j := by
  let P (uv : (Fin j → ι) × (Fin j → ι)) :=
    integerTupleProduct b uv.1 = integerTupleProduct b uv.2
  let R (uv : (Fin j → ι) × (Fin j → ι)) :=
    W ∣ Int.natAbs ((integerTupleProduct b uv.1 : ℤ) - (integerTupleProduct b uv.2 : ℤ))
  have hImp (uv : (Fin j → ι) × (Fin j → ι)) (h : P uv) : R uv := by
    dsimp [P] at h
    simp [R, h]
  unfold MasterEnergy.collisionCount diagonalCount residualCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext uv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      unit_tupleProduct_eq_iff_dvd_natAbs_sub b b' hb']
    change R uv ↔ P uv ∨ ¬ P uv ∧ R uv
    by_cases h : P uv
    · simp [h, hImp uv h]
    · simp [h]
  · exact Finset.disjoint_left.mpr fun uv h₁ h₂ =>
      (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2

end BPSW.MasterDiagonal

#check @BPSW.MasterDiagonal.card_diagonalFiber_le_factorial
#check @BPSW.MasterDiagonal.diagonalCount_le_card_pow_mul_factorial
#check @BPSW.MasterDiagonal.unit_tupleProduct_eq_iff_dvd_natAbs_sub
#check @BPSW.MasterDiagonal.collisionCount_eq_diagonalCount_add_residualCount
#print axioms BPSW.MasterDiagonal.card_diagonalFiber_le_factorial
#print axioms BPSW.MasterDiagonal.diagonalCount_le_card_pow_mul_factorial
#print axioms BPSW.MasterDiagonal.unit_tupleProduct_eq_iff_dvd_natAbs_sub
#print axioms BPSW.MasterDiagonal.collisionCount_eq_diagonalCount_add_residualCount
