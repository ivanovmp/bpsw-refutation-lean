import BPSW.MasterDiagonal
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatAbs

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MasterResidual

open BPSW.MasterDiagonal

/-- A positive integer at most z^L has at most 2^L squarefree divisors
whose prime factors are all at least z. -/
theorem card_squarefree_divisors_le {a z L : ℕ} (S : Finset ℕ)
    (ha : 0 < a) (hz : 2 ≤ z) (hSize : a ≤ z ^ L)
    (hSquarefree : ∀ W ∈ S, Squarefree W)
    (hFactors : ∀ W ∈ S, ∀ p : ℕ, p.Prime → p ∣ W → z ≤ p) :
    (S.filter fun W => W ∣ a).card ≤ 2 ^ L := by
  let P := a.primeFactors.filter fun p => z ≤ p
  have hDvd : (∏ p ∈ P, p) ∣ a :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)).trans
      a.prod_primeFactors_dvd
  have hCard : P.card ≤ L := by
    have hProd : z ^ P.card ≤ ∏ p ∈ P, p :=
      Finset.pow_card_le_prod P (fun p => p) z (fun p hp => (Finset.mem_filter.mp hp).2)
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by decide : 1 < 2) hz)).mp
      (hProd.trans ((Nat.le_of_dvd ha hDvd).trans hSize))
  calc
    _ ≤ P.powerset.card := by
      apply Finset.card_le_card_of_injOn Nat.primeFactors
      · intro W hW
        obtain ⟨hWS, hWa⟩ := Finset.mem_filter.mp hW
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hPrime, hDvd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Finset.mem_filter.mpr
          ⟨hPrime.mem_primeFactors (hDvd.trans hWa) ha.ne', hFactors W hWS p hPrime hDvd⟩
      · intro W₁ h₁ W₂ h₂ hEq
        have h₁S := (Finset.mem_filter.mp h₁).1
        have h₂S := (Finset.mem_filter.mp h₂).1
        rw [← Nat.prod_primeFactors_of_squarefree (hSquarefree W₁ h₁S),
          ← Nat.prod_primeFactors_of_squarefree (hSquarefree W₂ h₂S), hEq]
    _ = 2 ^ P.card := Finset.card_powerset P
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hCard

variable {ι : Type*} [Fintype ι]

/-- Summing the weighted residual counts can charge each unequal pair
at most once per squarefree divisor of its nonzero difference. -/
theorem weighted_residualCount_le (S : Finset ℕ) (b : ι → ℕ) (w : ℕ → ℝ)
    {X z j L : ℕ} {H : ℝ} (hz : 2 ≤ z) (hSize : X ^ j ≤ z ^ L)
    (hb : ∀ i, b i ≤ X) (hSquarefree : ∀ W ∈ S, Squarefree W)
    (hFactors : ∀ W ∈ S, ∀ p : ℕ, p.Prime → p ∣ W → z ≤ p)
    (hH : 0 ≤ H) (hWeight : ∀ W ∈ S, w W * (W.totient : ℝ) ≤ H) :
    (∑ W ∈ S, w W * (W.totient : ℝ) * (residualCount b W j : ℝ)) ≤
      (Fintype.card ι : ℝ) ^ (2 * j) * 2 ^ L * H := by
  let a (uv : (Fin j → ι) × (Fin j → ι)) : ℕ :=
    Int.natAbs ((integerTupleProduct b uv.1 : ℤ) - (integerTupleProduct b uv.2 : ℤ))
  let term (W : ℕ) (uv : (Fin j → ι) × (Fin j → ι)) : ℝ :=
    if integerTupleProduct b uv.1 ≠ integerTupleProduct b uv.2 ∧ W ∣ a uv then
      w W * (W.totient : ℝ) else 0
  have hExpand (W : ℕ) :
      w W * (W.totient : ℝ) * (residualCount b W j : ℝ) = ∑ uv, term W uv := by
    unfold residualCount term a
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hProd (u : Fin j → ι) : integerTupleProduct b u ≤ X ^ j := by
    have h := Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin j)))
      (f := fun k => b (u k)) (g := fun _ => X) (fun k _ => hb (u k))
    simpa only [integerTupleProduct, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hPair (uv : (Fin j → ι) × (Fin j → ι)) :
      (∑ W ∈ S, term W uv) ≤ (2 : ℝ) ^ L * H := by
    by_cases hNe : integerTupleProduct b uv.1 = integerTupleProduct b uv.2
    · simp [term, hNe, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ L) hH]
    · have hPos : 0 < a uv := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hNe))
      have hDiff : a uv ≤ X ^ j := by
        dsimp [a]
        rcases le_total (integerTupleProduct b uv.1) (integerTupleProduct b uv.2) with h | h
        · rw [Int.natAbs_natCast_sub_natCast_of_le h]
          exact (Nat.sub_le _ _).trans (hProd uv.2)
        · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
          exact (Nat.sub_le _ _).trans (hProd uv.1)
      have hd : ((S.filter fun W => W ∣ a uv).card : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast card_squarefree_divisors_le S hPos hz (hDiff.trans hSize) hSquarefree hFactors
      have hFilter : (S.filter fun W =>
          integerTupleProduct b uv.1 ≠ integerTupleProduct b uv.2 ∧ W ∣ a uv) =
          S.filter (fun W => W ∣ a uv) := by
        ext W
        simp [hNe]
      simp only [term, ← Finset.sum_filter, hFilter]
      calc
        _ ≤ ∑ W ∈ S.filter (fun W => W ∣ a uv), H :=
          Finset.sum_le_sum (fun W hW => hWeight W (Finset.mem_filter.mp hW).1)
        _ ≤ (2 : ℝ) ^ L * H := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hd hH
  calc
    _ = ∑ W ∈ S, ∑ uv, term W uv := Finset.sum_congr rfl fun W _ => hExpand W
    _ = ∑ uv, ∑ W ∈ S, term W uv := Finset.sum_comm
    _ ≤ ∑ _uv : (Fin j → ι) × (Fin j → ι), (2 : ℝ) ^ L * H :=
      Finset.sum_le_sum (fun uv _ => hPair uv)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_pi_const, Nat.cast_mul, Nat.cast_pow, ← pow_add, two_mul, mul_assoc]

end BPSW.MasterResidual

#check @BPSW.MasterResidual.card_squarefree_divisors_le
#check @BPSW.MasterResidual.weighted_residualCount_le
#print axioms BPSW.MasterResidual.card_squarefree_divisors_le
#print axioms BPSW.MasterResidual.weighted_residualCount_le
