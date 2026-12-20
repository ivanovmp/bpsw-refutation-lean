import Variants.Common

/-!
Variant 1 of 6: Weak BPSW (WW) — Base-2 Fermat test + Ordinary Lucas test,
with Selfridge Method A parameter selector (D_k = (-1)^k (2k + 5), P = 1, Q_k = (1 - D_k)/4).
-/

namespace BPSW.Variants.WW_WeakBPSW

abbrev test : ℕ → Bool := BPSW.bpswWW

/-- Unfolded mathematical specification of `test`. -/
theorem spec (n : ℕ) :
    let D (k : ℕ) : ℤ := (-1 : ℤ) ^ k * ((2 * k + 5 : ℕ) : ℤ)
    let Q (k : ℕ) : ℤ := (1 - D k) / 4
    test n = true ↔
      n = 2 ∨ ∃ k : ℕ,
        (3 ≤ n ∧ Odd n ∧ (∀ a : ℕ, n ≠ a ^ 2) ∧
          ((jacobiSym (D k) n = -1 ∧ ∀ j < k, jacobiSym (D j) n ≠ -1) ∧
            ∀ j ≤ k, ¬ (1 < Nat.gcd (D j).natAbs n ∧ Nat.gcd (D j).natAbs n < n)) ∧
          Nat.gcd (Q k).natAbs n = 1) ∧
        ((2 : ZMod n) ^ (n - 1) = 1) ∧
        (BPSW.lucasU (1 : ZMod n) (Q k : ZMod n) (n + 1) = 0) :=
  BPSW.bpswWW_spec n

/-- Every prime number passes `test`. -/
theorem accepts_prime {p : ℕ} (hp : Nat.Prime p) : test p = true :=
  BPSW.bpswWW_accepts_prime hp

/-- Infinitely many squarefree composites pass `test`, with arbitrarily large prime divisors. -/
theorem unbounded_composites (B : ℕ) :
    ∃ N a : ℕ, B < N ∧ B < a ∧ 1 < a ∧ a < N ∧ a.Prime ∧ a ∣ N ∧
      Squarefree N ∧ ¬ Nat.Prime N ∧ test N = true := by
  obtain ⟨N, a, hBa, ha1, haN, hap, had, hN⟩ := BPSW.Variants.full_with_large_prime_divisor B
  have hAll := BPSW.Variants.fullNeighbour_passes_all_six hN
  exact ⟨N, a, hBa.trans haN, hBa, ha1, haN, hap, had, hN.squarefree, hN.not_prime, hAll.1⟩

/-- Refutation: `test` does not characterize the primes. -/
theorem not_correct : ¬ (∀ n : ℕ, test n = true ↔ Nat.Prime n) := by
  intro h
  obtain ⟨N, _, _, _, _, _, _, _, _, hnp, hpass⟩ := unbounded_composites 0
  exact hnp ((h N).mp hpass)

end BPSW.Variants.WW_WeakBPSW

#print axioms BPSW.Variants.WW_WeakBPSW.spec
#print axioms BPSW.Variants.WW_WeakBPSW.accepts_prime
#print axioms BPSW.Variants.WW_WeakBPSW.unbounded_composites
#print axioms BPSW.Variants.WW_WeakBPSW.not_correct
