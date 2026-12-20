import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

set_option Elab.async false

namespace BPSW.CleanLarge

private theorem card_multiples {I : Finset ℕ} {X m : ℕ} (hm : 0 < m) (f : ℕ → ℕ)
    (hf : Set.InjOn f (↑I : Set ℕ)) (hi : ∀ i ∈ I, 0 < f i ∧ f i ≤ X) :
    (I.filter fun i => m ∣ f i).card ≤ X / m := by
  calc
    _ ≤ (Finset.Icc 1 (X / m)).card := by
      apply Finset.card_le_card_of_injOn (fun i => f i / m)
      · intro i hi'
        obtain ⟨hiI, hdvd⟩ := Finset.mem_filter.mp hi'
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (hi i hiI).1 hdvd) hm, Nat.div_le_div_right (hi i hiI).2⟩
      · intro i hi' j hj' he
        obtain ⟨hiI, hdi⟩ := Finset.mem_filter.mp hi'
        obtain ⟨hjI, hdj⟩ := Finset.mem_filter.mp hj'
        apply hf hiI hjI
        simpa only [Nat.div_mul_cancel hdi, Nat.div_mul_cancel hdj] using
          congrArg (fun q => q * m) he
    _ = _ := by simp

/-- Count indices with either neighbor a multiple of the modulus. -/
theorem bound {I : Finset ℕ} {X m : ℕ} (hm : 0 < m) (hi : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) :
    ((I.filter fun i => m ∣ i-1 ∨ m ∣ i+1).card : ℝ) ≤ 2 * (X : ℝ) / m := by
  have hminus := card_multiples hm (I := I) (X := X) (fun i => i-1)
    (by
      intro i hi' j hj' he
      have hi₀ := (hi i hi').1
      have hj₀ := (hi j hj').1
      change i - 1 = j - 1 at he
      omega)
    (fun i hi' => by have h := hi i hi'; omega)
  have hplus := card_multiples hm (I := I) (X := X) (fun i => i+1)
    (fun _ _ _ _ he => Nat.add_right_cancel he)
    (fun i hi' => ⟨Nat.succ_pos _, (hi i hi').2⟩)
  have hfilter : (I.filter fun i => m ∣ i-1 ∨ m ∣ i+1) =
      (I.filter fun i => m ∣ i-1) ∪ (I.filter fun i => m ∣ i+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, and_or_left]
  have hcount : (I.filter fun i => m ∣ i-1 ∨ m ∣ i+1).card ≤ 2 * (X / m) := by
    rw [hfilter, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hminus hplus)
  have hdiv : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).2
    exact_mod_cast Nat.div_mul_le_self X m
  calc
    _ ≤ (2 : ℝ) * ((X / m : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ 2 * ((X : ℝ) / m) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = _ := (mul_div_assoc _ _ _).symm

end BPSW.CleanLarge

#check @BPSW.CleanLarge.bound
#print axioms BPSW.CleanLarge.bound
