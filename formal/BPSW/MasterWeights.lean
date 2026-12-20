import BPSW.MasterException

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterWeights

open MasterUpper MasterException

/-- The probability of a given squarefree product may be bounded using
just simultaneous inclusion. In particular no conditioning on success
is permitted when supplying that bound. -/
theorem weight_le_power {W k : ℕ} {a w : ℝ} (p : ℕ → ℝ)
    (hs : Squarefree W) (hk : W.primeFactors.card ≤ k) (ha : 1 ≤ a)
    (hw : 0 ≤ w) (hinc : w ≤ ∏ r ∈ W.primeFactors, p r)
    (hp : ∀ r ∈ W.primeFactors, 0 ≤ p r ∧ p r * (r : ℝ) ≤ a) :
    w * (W.totient : ℝ) ≤ a ^ k := by
  calc
    _ ≤ w * (W : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast W.totient_le) hw
    _ ≤ (∏ r ∈ W.primeFactors, p r) * (W : ℝ) :=
      mul_le_mul_of_nonneg_right hinc (Nat.cast_nonneg _)
    _ = ∏ r ∈ W.primeFactors, (p r * (r : ℝ)) := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
    _ ≤ ∏ _r ∈ W.primeFactors, a :=
      Finset.prod_le_prod (fun r hr => mul_nonneg (hp r hr).1 (Nat.cast_nonneg _))
        (fun r hr => (hp r hr).2)
    _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ ha hk

/-- The total diagonal weight uses only the number and size of factors
and the mass of all moduli before any further restriction. -/
theorem total_le_power {S : Finset ℕ} {X k : ℕ} {w : ℕ → ℝ}
    (hX : 0 < X) (hw : ∀ W ∈ S, 0 ≤ w W) (hmass : ∑ W ∈ S, w W ≤ 1)
    (hs : ∀ W ∈ S, Squarefree W) (hk : ∀ W ∈ S, W.primeFactors.card ≤ k)
    (hp : ∀ W ∈ S, ∀ r ∈ W.primeFactors, r ≤ X) :
    ∑ W ∈ S, w W * (W.totient : ℝ) ≤ (X : ℝ) ^ k := by
  calc
    _ ≤ ∑ W ∈ S, w W * (X : ℝ) ^ k := by
      refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (hw W hW)
      have hWle : W.totient ≤ X ^ k := calc
        _ ≤ W := W.totient_le
        _ = ∏ r ∈ W.primeFactors, r := (Nat.prod_primeFactors_of_squarefree (hs W hW)).symm
        _ ≤ ∏ _r ∈ W.primeFactors, X := Finset.prod_le_prod' (hp W hW)
        _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hX (hk W hW)
      exact_mod_cast hWle
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hmass

/-- A separation test involving only natural powers, with no
factorial or totient sum remaining in the comparison. -/
theorem numerical_gap {S : Finset ℕ} {w : ℕ → ℝ} {a X k j L R M N d n : ℕ}
    (hN : 0 < N) (hsum : ∑ W ∈ S, w W * (W.totient : ℝ) ≤ (X : ℝ) ^ k)
    (hdiag : X ^ k * j ^ j ≤ N ^ j)
    (T : Finset ↥S) (hmass : 1 ≤ (M : ℝ) * (∑ W ∈ T, w W.val))
    (hgap : M * (R * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < d ^ n) :
    (R : ℝ) * ((2 : ℝ) ^ (2 * j) * ((∑ W ∈ S, w W * (W.totient : ℝ)) *
      (j.factorial : ℝ) / (N : ℝ) ^ j + (2 : ℝ) ^ L * (a : ℝ) ^ k)) <
      (∑ W ∈ T, w W.val) * (d : ℝ) ^ n := by
  have hfrac : (∑ W ∈ S, w W * (W.totient : ℝ)) *
      (j.factorial : ℝ) / (N : ℝ) ^ j ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (N : ℝ) ^ j)).mpr
    refine le_trans (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)) ?_
    exact_mod_cast (Nat.mul_le_mul_left (X ^ k) j.factorial_le_pow).trans hdiag
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  calc
    _ ≤ (M : ℝ) * ((R : ℝ) * ((2 : ℝ) ^ (2 * j) *
        (1 + (2 : ℝ) ^ L * (a : ℝ) ^ k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left hfrac _) (by positivity))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ < (d : ℝ) ^ n := by exact_mod_cast hgap
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hmass

end BPSW.MasterWeights

#check @BPSW.MasterWeights.weight_le_power
#print axioms BPSW.MasterWeights.weight_le_power
#check @BPSW.MasterWeights.total_le_power
#print axioms BPSW.MasterWeights.total_le_power
#check @BPSW.MasterWeights.numerical_gap
#print axioms BPSW.MasterWeights.numerical_gap
