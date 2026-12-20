import BPSW.ComponentImplications
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Every odd prime passes the base-2 strong Miller--Rabin component. -/

namespace BPSW

/-- Over an integral domain the Fermat power condition forces a strong branch.
This is precisely where primality excludes nontrivial square roots of one. -/
theorem fermat_power_implies_strong {R : Type*} [CommRing R] [IsDomain R]
    (a : R) (s d : ℕ) (h : a ^ (2 ^ s * d) = 1) :
    a ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ a ^ (2 ^ r * d) = -1 := by
  induction s with
  | zero => exact Or.inl (by simpa using h)
  | succ s ih =>
      have hsquare : (a ^ (2 ^ s * d)) ^ 2 = 1 := by
        calc
          (a ^ (2 ^ s * d)) ^ 2 = a ^ ((2 ^ s * d) * 2) := (pow_mul _ _ _).symm
          _ = a ^ (2 ^ (s + 1) * d) := by congr 1; rw [pow_succ]; ring
          _ = 1 := h
      rcases sq_eq_one_iff.mp hsquare with h₁ | hm₁
      · rcases ih h₁ with hd | ⟨r, hrs, hr⟩
        · exact Or.inl hd
        · exact Or.inr ⟨r, Nat.lt_succ_of_lt hrs, hr⟩
      · exact Or.inr ⟨s, Nat.lt_succ_self s, hm₁⟩

/-- Every prime other than two satisfies the base-2 Fermat condition. -/
theorem prime_implies_fermat2 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Fermat2 p := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    exact hp2 (Nat.le_antisymm hle hp.two_le)
  exact ZMod.pow_card_sub_one_eq_one htwo

/-- Primes other than two pass the original strong Miller--Rabin disjunction.
The input wrapper handles p = 2 separately. -/
theorem prime_implies_strongMR2 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    StrongMR2 p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : p - 1 ≠ 0 := by have := hp.two_le; omega
  obtain ⟨s, d, hd, hpd⟩ := Nat.exists_eq_two_pow_mul_odd hn
  refine ⟨s, d, hpd, hd, fermat_power_implies_strong (2 : ZMod p) s d ?_⟩
  have hf : (2 : ZMod p) ^ (p - 1) = 1 := prime_implies_fermat2 hp hp2
  rwa [hpd] at hf

#print axioms fermat_power_implies_strong
#print axioms prime_implies_fermat2
#print axioms prime_implies_strongMR2

end BPSW
