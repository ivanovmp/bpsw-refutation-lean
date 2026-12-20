import BPSW.NegFifteenClass
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.OldOddPower

open OldPowerImage OldProjection

/-- If L is a multiple of the two-primary part of the exponent, the
odd part of the exponent annihilates each L-th power. -/
theorem exists_odd_power_of_exponent {U : Type*} [CommGroup U] [Finite U] {L : ℕ}
    (hL : 2 ^ (Monoid.exponent U).factorization 2 ∣ L) :
    ∀ x : U, ∃ n : ℕ, Odd n ∧ (x ^ L) ^ n = 1 := by
  intro x
  let n := ordCompl[2] (Monoid.exponent U)
  have hn : Odd n :=
    Nat.not_even_iff_odd.mp fun hEven =>
      Nat.not_dvd_ordCompl Nat.prime_two Monoid.exponent_ne_zero_of_finite
        (even_iff_two_dvd.mp hEven)
  have hDvd : Monoid.exponent U ∣ L * n := by
    calc
      Monoid.exponent U = 2 ^ (Monoid.exponent U).factorization 2 * n :=
        (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
      _ ∣ L * n := mul_dvd_mul hL dvd_rfl
  refine ⟨n, hn, ?_⟩
  rw [← pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent x).trans hDvd)

/-- Odd annihilating powers in the two original groups give an odd
annihilating power in the product with the quotient. -/
theorem exists_odd_power_oldGroup {A U : Type*} [CommGroup A] [CommGroup U]
    (K : Subgroup U) (E : ℕ) {L : ℕ}
    (hA : ∀ a : A, ∃ m : ℕ, Odd m ∧ (a ^ L) ^ m = 1)
    (hU : ∀ u : U, ∃ n : ℕ, Odd n ∧ (u ^ L) ^ n = 1) :
    ∀ g : oldGroup A K E, ∃ n : ℕ, Odd n ∧ (g ^ L) ^ n = 1 := by
  rintro ⟨a, y⟩
  let f := QuotientGroup.mk' (powerImage K E)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (powerImage K E) y
  obtain ⟨m, hm, ha⟩ := hA a
  obtain ⟨n, hn, hu⟩ := hU u
  refine ⟨m * n, hm.mul hn, ?_⟩
  apply Prod.ext
  · change (a ^ L) ^ (m * n) = 1
    rw [pow_mul, ha, one_pow]
  · change (f u ^ L) ^ (m * n) = 1
    rw [← map_pow, ← map_pow, Nat.mul_comm m n, pow_mul, hu, one_pow, map_one]

open NegFifteenClass NegFifteenProduct NegFifteenFullNeighbours

/-- The two exponent divisibilities supply the paid-coordinate hypothesis
of the construction and ensure that its entire prescribed class has odd order. -/
theorem class_or_mixed_of_exponents {d Q : ℕ} [NeZero d] [NeZero Q]
    (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1 - p) ^ L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e : ℝ) (hpure : pure B u v K ((E : ℝ) ^ 2 * e)) :
    ∃ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      Odd (orderOf (g ^ L)) ∧
      (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) ∧
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g ^ L) →
        Gap B p q e L t₀ E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  have hPaidOdd := exists_odd_power_of_exponent hPaid
  obtain ⟨g, t₀, hg, ht₀, hTrial⟩ :=
    class_or_mixed B t u v K hu hv hB hOld hd ht ht2 p hp hp1 L heq hq hq1 E M hm hL
      hPaidOdd e hpure
  obtain ⟨n, hn, hPow⟩ :=
    exists_odd_power_oldGroup K E hPaidOdd (exists_odd_power_of_exponent hLabel) g
  exact ⟨g, t₀, hn.of_dvd_nat (orderOf_dvd_of_pow_eq_one hPow), hg, ht₀, hTrial⟩

end BPSW.OldOddPower

#check @BPSW.OldOddPower.exists_odd_power_of_exponent
#check @BPSW.OldOddPower.exists_odd_power_oldGroup
#check @BPSW.OldOddPower.class_or_mixed_of_exponents
#print axioms BPSW.OldOddPower.exists_odd_power_of_exponent
#print axioms BPSW.OldOddPower.exists_odd_power_oldGroup
#print axioms BPSW.OldOddPower.class_or_mixed_of_exponents
