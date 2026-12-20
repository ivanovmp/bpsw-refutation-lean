import BPSW.OrderRatio

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.OrderSurvive

variable {ι : Type*} {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

/-- Forced positions, shared positions, and positions killed by the
power are the only possible losses from the first draw. -/
theorem power (I F B : Finset ι) (x y : ∀ i, G i) (j L X : ℕ)
    (hX : 0 < X)
    (hx : ∀ i ∈ I, Nat.card (G i) ≤ X)
    (hf : ∀ i ∈ I, i ∈ F → orderOf (x i) ≤ L)
    (hy : ∀ i ∈ I, i ∉ F → i ∉ B → y i = 1) :
    (∏ i ∈ I, orderOf (x i)) ≤
      L ^ (I ∩ F).card * X ^ (I ∩ B).card *
        (∏ i ∈ I, Nat.gcd (Nat.card (G i)) j) *
        X ^ (I.filter fun i => (x i / y i) ^ j ≠ 1).card := by
  let g (i : ι) := Nat.gcd (Nat.card (G i)) j
  have pos (i : ι) : 1 ≤ g i := Nat.gcd_pos_of_pos_left j Nat.card_pos
  have point (i) (hi : i ∈ I) : orderOf (x i) ≤
      (if i ∈ F then L else 1) * (if i ∈ B then X else 1) * g i *
        (if (x i / y i) ^ j ≠ 1 then X else 1) := by
    have cap : orderOf (x i) ≤ X :=
      (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (x i))).trans (hx i hi)
    have h1 : 1 ≤ (if i ∈ B then X else 1) := by split <;> omega
    have h2 : 1 ≤ (if (x i / y i) ^ j ≠ 1 then X else 1) := by split <;> omega
    by_cases h : i ∈ F
    · rw [if_pos h]
      simpa only [one_mul, mul_one] using
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hf i hi h) h1) (pos i)) h2
    rw [if_neg h, one_mul]
    by_cases h' : i ∈ B
    · rw [if_pos h']
      simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul cap (pos i)) h2
    rw [if_neg h', one_mul, hy i hi h h', div_one]
    by_cases he : x i ^ j = 1
    · rw [if_neg (not_not.mpr he), mul_one]
      exact Nat.le_of_dvd (pos i)
        (Nat.dvd_gcd (orderOf_dvd_natCard _) (orderOf_dvd_iff_pow_eq_one.mpr he))
    · rw [if_pos he]
      simpa only [one_mul] using Nat.mul_le_mul (pos i) cap
  have hh := Finset.prod_le_prod' point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_filter, ← Finset.prod_filter, ← Finset.prod_filter,
    Finset.prod_const, Finset.prod_const, Finset.prod_const] at hh
  simpa only [Finset.filter_mem_eq_inter, g] using hh

/-- A strict budget deficit forces at least l+1 active local factors. -/
theorem survivors (I F B : Finset ι) (x y : ∀ i, G i) (j L X l : ℕ)
    (hX : 0 < X)
    (hx : ∀ i ∈ I, Nat.card (G i) ≤ X)
    (hf : ∀ i ∈ I, i ∈ F → orderOf (x i) ≤ L)
    (hy : ∀ i ∈ I, i ∉ F → i ∉ B → y i = 1)
    (hgap : L ^ (I ∩ F).card * X ^ (I ∩ B).card *
        (∏ i ∈ I, Nat.gcd (Nat.card (G i)) j) * X ^ l <
      ∏ i ∈ I, orderOf (x i)) :
    l < (I.filter fun i => (x i / y i) ^ j ≠ 1).card := by
  by_contra! h
  exact hgap.not_ge ((power I F B x y j L X hX hx hf hy).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX h)))

end BPSW.OrderSurvive

#check @BPSW.OrderSurvive.power
#check @BPSW.OrderSurvive.survivors
#print axioms BPSW.OrderSurvive.power
#print axioms BPSW.OrderSurvive.survivors
