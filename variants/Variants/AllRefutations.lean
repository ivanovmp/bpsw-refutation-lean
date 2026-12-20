import Variants.WW_WeakBPSW
import Variants.SW_StrongMRWeakLucas
import Variants.WS_WeakFermatStrongLucas
import Variants.SS_StrongBPSW_MethodA
import Variants.SS_StrongBPSW_MethodAStar
import Variants.EnhancedBPSW_BFW2021

/-!
Summary showcase of all six formally refuted BPSW primality test variants:
  1. WW_WeakBPSW.test
  2. SW_StrongMRWeakLucas.test
  3. WS_WeakFermatStrongLucas.test
  4. SS_StrongBPSW_MethodA.test
  5. SS_StrongBPSW_MethodAStar.test
  6. EnhancedBPSW_BFW2021.test
-/

namespace BPSW.Variants.AllRefutations

/-- Every prime number is accepted by all six BPSW variants. -/
theorem all_six_accept_primes {p : ℕ} (hp : Nat.Prime p) :
    WW_WeakBPSW.test p = true ∧
    SW_StrongMRWeakLucas.test p = true ∧
    WS_WeakFermatStrongLucas.test p = true ∧
    SS_StrongBPSW_MethodA.test p = true ∧
    SS_StrongBPSW_MethodAStar.test p = true ∧
    EnhancedBPSW_BFW2021.test p = true :=
  ⟨WW_WeakBPSW.accepts_prime hp,
   SW_StrongMRWeakLucas.accepts_prime hp,
   WS_WeakFermatStrongLucas.accepts_prime hp,
   SS_StrongBPSW_MethodA.accepts_prime hp,
   SS_StrongBPSW_MethodAStar.accepts_prime hp,
   EnhancedBPSW_BFW2021.accepts_prime hp⟩

/-- For every bound B, one and the same squarefree composite N with a prime
divisor a (B < a < N) passes all six BPSW variants simultaneously. -/
theorem unbounded_common_composite_all_six (B : ℕ) :
    ∃ N a : ℕ, B < N ∧ B < a ∧ 1 < a ∧ a < N ∧ a.Prime ∧ a ∣ N ∧
      Squarefree N ∧ ¬ Nat.Prime N ∧
      WW_WeakBPSW.test N = true ∧
      SW_StrongMRWeakLucas.test N = true ∧
      WS_WeakFermatStrongLucas.test N = true ∧
      SS_StrongBPSW_MethodA.test N = true ∧
      SS_StrongBPSW_MethodAStar.test N = true ∧
      EnhancedBPSW_BFW2021.test N = true := by
  obtain ⟨N, a, hBa, ha1, haN, hap, had, hN⟩ := BPSW.Variants.full_with_large_prime_divisor B
  obtain ⟨hWW, hSW, hWS, hSS, hAStar, hEnh⟩ := BPSW.Variants.fullNeighbour_passes_all_six hN
  exact ⟨N, a, hBa.trans haN, hBa, ha1, haN, hap, had, hN.squarefree, hN.not_prime,
    hWW, hSW, hWS, hSS, hAStar, hEnh⟩

/-- All six BPSW variants fail to characterize the prime numbers. -/
theorem all_six_not_correct :
    (¬ ∀ n : ℕ, WW_WeakBPSW.test n = true ↔ Nat.Prime n) ∧
    (¬ ∀ n : ℕ, SW_StrongMRWeakLucas.test n = true ↔ Nat.Prime n) ∧
    (¬ ∀ n : ℕ, WS_WeakFermatStrongLucas.test n = true ↔ Nat.Prime n) ∧
    (¬ ∀ n : ℕ, SS_StrongBPSW_MethodA.test n = true ↔ Nat.Prime n) ∧
    (¬ ∀ n : ℕ, SS_StrongBPSW_MethodAStar.test n = true ↔ Nat.Prime n) ∧
    (¬ ∀ n : ℕ, EnhancedBPSW_BFW2021.test n = true ↔ Nat.Prime n) :=
  ⟨WW_WeakBPSW.not_correct,
   SW_StrongMRWeakLucas.not_correct,
   WS_WeakFermatStrongLucas.not_correct,
   SS_StrongBPSW_MethodA.not_correct,
   SS_StrongBPSW_MethodAStar.not_correct,
   EnhancedBPSW_BFW2021.not_correct⟩

end BPSW.Variants.AllRefutations

#print axioms BPSW.Variants.AllRefutations.all_six_accept_primes
#print axioms BPSW.Variants.AllRefutations.unbounded_common_composite_all_six
#print axioms BPSW.Variants.AllRefutations.all_six_not_correct
