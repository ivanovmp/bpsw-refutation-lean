import Variants.Common

/-!
Variant 6 of 6: Enhanced BPSW (Baillie, Fiori, Wagstaff, Math. Comp. 90, 2021):
  - Selfridge Method A* (P = 5, Q = 5 when D = 5; else P = 1, Q = (1 - D)/4)
  - Base-2 Strong Miller-Rabin test
  - Strong Lucas test
  - Extra Lucas-V congruence: V_{n+1}(P, Q) = 2 * Q (mod n)
  - Extra Euler-Jacobi congruence: Q^{(n+1)/2} = Q * jacobiSym(Q, n) (mod n)
-/

namespace BPSW.Variants.EnhancedBPSW_BFW2021

abbrev test : ℕ → Bool := BPSW.Variants.bpswEnhanced2021

/-- Unfolded mathematical specification of Enhanced BPSW (2021). -/
theorem spec (n : ℕ) :
    let D (k : ℕ) : ℤ := (-1 : ℤ) ^ k * ((2 * k + 5 : ℕ) : ℤ)
    let P (k : ℕ) : ℤ := if k = 0 then 5 else 1
    let Q (k : ℕ) : ℤ := if k = 0 then 5 else (1 - D k) / 4
    test n = true ↔
      n = 2 ∨ ∃ k : ℕ,
        (3 ≤ n ∧ Odd n ∧ (∀ a : ℕ, n ≠ a ^ 2) ∧
          ((jacobiSym (D k) n = -1 ∧ ∀ j < k, jacobiSym (D j) n ≠ -1) ∧
            ∀ j ≤ k, ¬ (1 < Nat.gcd (D j).natAbs n ∧ Nat.gcd (D j).natAbs n < n)) ∧
          Nat.gcd (Q k).natAbs n = 1) ∧
        (∃ s d : ℕ, n - 1 = 2 ^ s * d ∧ Odd d ∧
          ((2 : ZMod n) ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ (2 : ZMod n) ^ (2 ^ r * d) = -1)) ∧
        (∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
          (BPSW.lucasU (P k : ZMod n) (Q k : ZMod n) e = 0 ∨
            ∃ r : ℕ, r < t ∧ BPSW.lucasV (P k : ZMod n) (Q k : ZMod n) (2 ^ r * e) = 0)) ∧
        (BPSW.lucasV (P k : ZMod n) (Q k : ZMod n) (n + 1) = 2 * (Q k : ZMod n)) ∧
        ((Q k : ZMod n) ^ ((n + 1) / 2) = (Q k : ZMod n) * (jacobiSym (Q k) n : ZMod n)) := by
  simpa only [test, AcceptsEnhanced2021, GuardedAcceptsAStar, InputGuardsAStar,
    Selected, SelectedCore, NoProperFactorAt, StrongMR2, StrongLucas, LucasV2Q,
    EulerJacobiQ, methodAStarQ, methodAStarP, selfridgeQ, selfridgeD, and_assoc]
    using BPSW.Variants.bpswEnhanced2021_spec n

/-- Every prime number passes Enhanced BPSW (2021). -/
theorem accepts_prime {p : ℕ} (hp : Nat.Prime p) : test p = true :=
  BPSW.Variants.bpswEnhanced2021_accepts_prime hp

/-- Infinitely many squarefree composites pass Enhanced BPSW (2021),
with arbitrarily large prime divisors. -/
theorem unbounded_composites (B : ℕ) :
    ∃ N a : ℕ, B < N ∧ B < a ∧ 1 < a ∧ a < N ∧ a.Prime ∧ a ∣ N ∧
      Squarefree N ∧ ¬ Nat.Prime N ∧ test N = true := by
  obtain ⟨N, a, hBa, ha1, haN, hap, had, hN⟩ := BPSW.Variants.full_with_large_prime_divisor B
  have hAll := BPSW.Variants.fullNeighbour_passes_all_six hN
  exact ⟨N, a, hBa.trans haN, hBa, ha1, haN, hap, had, hN.squarefree, hN.not_prime, hAll.2.2.2.2.2⟩

/-- Refutation: Enhanced BPSW (2021) does not characterize the primes. -/
theorem not_correct : ¬ (∀ n : ℕ, test n = true ↔ Nat.Prime n) := by
  intro h
  obtain ⟨N, _, _, _, _, _, _, _, _, hnp, hpass⟩ := unbounded_composites 0
  exact hnp ((h N).mp hpass)

end BPSW.Variants.EnhancedBPSW_BFW2021

#print axioms BPSW.Variants.EnhancedBPSW_BFW2021.spec
#print axioms BPSW.Variants.EnhancedBPSW_BFW2021.accepts_prime
#print axioms BPSW.Variants.EnhancedBPSW_BFW2021.unbounded_composites
#print axioms BPSW.Variants.EnhancedBPSW_BFW2021.not_correct
