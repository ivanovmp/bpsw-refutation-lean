import BPSW.InertPrimeResidual
import Mathlib.RingTheory.Coprime.Lemmas

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.InertPrefixResidual

open FibonacciQuotientRank (cast_fib_eq_lucasU)
open InertPrimeResidual (inert_prime_no_odd_lucasV inert_prime_fibonacci_half_successor)

private theorem half_successor {n : ℕ} (h4 : n % 4 = 1) :
    n + 1 = 2 * ((n + 1) / 2) := by omega

private theorem odd_half_successor {n : ℕ} (h4 : n % 4 = 1) :
    Odd ((n + 1) / 2) := Nat.odd_iff.mpr (by omega)

private theorem odd_of_mod_four {n : ℕ} (h4 : n % 4 = 1) : Odd n :=
  Nat.odd_iff.mpr (by omega)

private theorem strong_five_iff_half_U {N p : ℕ} (hN4 : N % 4 = 1)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hChar : jacobiSym 5 p = -1) (hpN : p ∣ N) :
    StrongLucas N 1 (-1) ↔ lucasU (1 : ZMod N) (-1) ((N + 1) / 2) = 0 := by
  constructor
  · rintro ⟨t, e, hNe, he, hU | ⟨r, hr, hV⟩⟩
    all_goals
      have ht0 : t ≠ 0 := by
        intro h
        rw [h, pow_zero, one_mul] at hNe
        have hOdd := Nat.odd_iff.mp he
        omega
      have ht2 : t < 2 := by
        by_contra hb
        have hd : (4 : ℕ) ∣ N + 1 := by
          rw [hNe]
          exact (pow_dvd_pow 2 (show 2 ≤ t by omega)).trans (dvd_mul_right _ _)
        obtain ⟨w, hw⟩ := hd
        omega
      have ht : t = 1 := by omega
      subst t
      rw [pow_one] at hNe
      have heHalf : e = (N + 1) / 2 := by omega
      subst e
    · exact hU
    · have hR : r = 0 := by omega
      subst r
      rw [pow_zero, one_mul] at hV
      have hpV : lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
        simpa only [map_lucasV, map_one, map_neg, map_zero] using
          congrArg (ZMod.castHom hpN (ZMod p)) hV
      exact (inert_prime_no_odd_lucasV hp hp4 hChar he hpV).elim
  · intro hU
    exact ⟨1, (N + 1) / 2, by simpa only [pow_one] using half_successor hN4,
      odd_half_successor hN4, Or.inl hU⟩

private theorem guarded_iff_first_five {N : ℕ} {scalar : ℕ → Prop}
    {native : (n : ℕ) → ZMod n → ZMod n → Prop}
    (hg : InputGuards N 0) (hScalar : scalar N) :
    GuardedAccepts scalar native N ↔ native N 1 (-1) := by
  have hQ : selfridgeQ 0 = -1 := by norm_num [selfridgeQ, selfridgeD]
  constructor
  · rintro (htwo | ⟨k, hk, _, hNative⟩)
    · have hN := hg.1
      omega
    have hk0 := selected_unique hk.2.2.2.1 hg.2.2.2.1
    subst k
    simpa only [hQ, Int.cast_neg, Int.cast_one] using hNative
  · intro hNative
    exact Or.inr ⟨0, hg, hScalar, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hNative⟩

private theorem input_guards_first_five {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hChar : jacobiSym 5 N = -1) : InputGuards N 0 := by
  have hGcd : Int.gcd 5 N = 1 := by
    by_contra hb
    have hh := jacobiSym.eq_zero_iff.mpr ⟨show N ≠ 0 by omega, hb⟩
    rw [hChar] at hh
    norm_num at hh
  have hSel : Selected N 0 := by
    refine ⟨⟨?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩, ?_⟩
    · simpa only [show selfridgeD 0 = 5 by decide] using hChar
    · intro j hj
      have hj0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hGcdNat : Nat.gcd 5 N = 1 := by simpa [Int.gcd_eq_natAbs] using hGcd
      simp only [NoProperFactorAt, selfridgeD_natAbs, show 2 * 0 + 5 = 5 by decide, hGcdNat]
      simp
  refine ⟨hN, hOdd, selectedCore_input_ne_square hSel.1, hSel, ?_⟩
  rw [show (selfridgeQ 0).natAbs = 1 by decide, Nat.gcd_one_left]

/-- Each designated prime divides the odd-stage Fibonacci term. Since the
designated primes are distinct, their product also divides that term. -/
theorem inert_prefix_dvd_fib_half_successor {N : ℕ} {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ p + 1 ∣ N + 1) :
    (∏ p ∈ S, p) ∣ Nat.fib ((N + 1) / 2) := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hNe
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (hPrime p hp).1 (hPrime q hq).1).mpr hNe)
  · intro p hp
    obtain ⟨hpPrime, hp4, hpChar, hpPeriod⟩ := hPrime p hp
    have hIndex : (p + 1) / 2 ∣ (N + 1) / 2 :=
      Nat.div_dvd_div (⟨(p + 1) / 2, half_successor hp4⟩ : 2 ∣ p + 1) hpPeriod
    exact Int.natCast_dvd_natCast.mpr
      ((inert_prime_fibonacci_half_successor hpPrime hp4 hpChar).trans (Nat.fib_dvd _ _ hIndex))

private theorem residual_quotient_iff {N M C w : ℕ} (hNC : N = M * C)
    (hM : M ∣ Nat.fib w) :
    lucasU (1 : ZMod N) (-1) w = 0 ↔ C ∣ Nat.fib w / M := by
  rw [← cast_fib_eq_lucasU, ZMod.natCast_eq_zero_iff, hNC, Nat.dvd_div_iff_mul_dvd hM]

private theorem prefix_product_pos {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos (fun p hp => (hPrime p hp).pos)

/-- After dividing out the paid prefix, the exact original Booleans require
divisibility of the resulting Fibonacci quotient by the entire cofactor. -/
theorem original_bools_iff_inert_prefix_residual {N C : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ p + 1 ∣ N + 1)
    (hNC : N = (∏ p ∈ S, p) * C) (hC : 0 < C) (hN4 : N % 4 = 1)
    (hChar : jacobiSym 5 N = -1) (hScalar : StrongMR2 N) :
    let M := ∏ p ∈ S, p
    M ∣ Nat.fib ((N + 1) / 2) ∧
      (bpswWW N = true ↔ C ∣ Nat.fib (N + 1) / M) ∧
      (bpswSW N = true ↔ C ∣ Nat.fib (N + 1) / M) ∧
      (bpswWS N = true ↔ C ∣ Nat.fib ((N + 1) / 2) / M) ∧
      (bpswSS N = true ↔ C ∣ Nat.fib ((N + 1) / 2) / M) := by
  dsimp only
  have hMhalf := inert_prefix_dvd_fib_half_successor hPrime
  have hIndex : (N + 1) / 2 ∣ N + 1 := ⟨2, (half_successor hN4).trans (Nat.mul_comm _ _)⟩
  have hMfull := hMhalf.trans (Nat.fib_dvd _ _ hIndex)
  obtain ⟨p, hpS⟩ := hS
  obtain ⟨hp, hp4, hpChar, _⟩ := hPrime p hpS
  have hpN : p ∣ N := by
    rw [hNC]
    exact (Finset.dvd_prod_of_mem _ hpS).trans (dvd_mul_right _ _)
  have hMpos := prefix_product_pos (fun p hp => (hPrime p hp).1)
  have hNpos : 0 < N := by rw [hNC]; exact Nat.mul_pos hMpos hC
  have hN3 : 3 ≤ N := calc
    3 ≤ p := by have := hp.two_le; omega
    _ ≤ N := Nat.le_of_dvd hNpos hpN
  have hg := input_guards_first_five hN3 (odd_of_mod_four hN4) hChar
  have hOrd : OrdinaryLucas N 1 (-1) ↔ C ∣ Nat.fib (N + 1) / (∏ p ∈ S, p) :=
    residual_quotient_iff hNC hMfull
  have hStrong := (strong_five_iff_half_U hN4 hp hp4 hpChar hpN).trans
    (residual_quotient_iff hNC hMhalf)
  have hF := strongMR2_implies_fermat2 hScalar
  exact ⟨hMhalf,
    (bpswWW_spec N).trans ((guarded_iff_first_five (native := OrdinaryLucas) hg hF).trans hOrd),
    (bpswSW_spec N).trans ((guarded_iff_first_five (native := OrdinaryLucas) hg hScalar).trans hOrd),
    (bpswWS_spec N).trans ((guarded_iff_first_five (native := StrongLucas) hg hF).trans hStrong),
    (bpswSS_spec N).trans ((guarded_iff_first_five (native := StrongLucas) hg hScalar).trans hStrong)⟩

/-- A nontrivial cofactor meeting the corresponding residual divisibility
gives a composite acceptance. The ordinary stage suffices for WW and SW,
and the odd stage suffices for all four original tests. -/
theorem not_correct_of_inert_prefix_residual {N C : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ p + 1 ∣ N + 1)
    (hNC : N = (∏ p ∈ S, p) * C) (hC : 1 < C) (hN4 : N % 4 = 1)
    (hChar : jacobiSym 5 N = -1) (hScalar : StrongMR2 N) :
    let M := ∏ p ∈ S, p
    (C ∣ Nat.fib (N + 1) / M → ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW) ∧
      (C ∣ Nat.fib ((N + 1) / 2) / M →
        ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW ∧ ¬ Correct AcceptsWS ∧ ¬ Correct AcceptsSS) := by
  dsimp only
  obtain ⟨_, _, hSW, _, hSS⟩ :=
    original_bools_iff_inert_prefix_residual hS hPrime hNC (zero_lt_one.trans hC) hN4 hChar hScalar
  have hMpos := prefix_product_pos (fun p hp => (hPrime p hp).1)
  obtain ⟨p, hp⟩ := hS
  have hM : 1 < ∏ q ∈ S, q :=
    (hPrime p hp).1.one_lt.trans_le (Nat.le_of_dvd hMpos (Finset.dvd_prod_of_mem _ hp))
  have hComposite : ¬ N.Prime := by
    rw [hNC]
    exact Nat.not_prime_mul hM.ne' hC.ne'
  constructor
  · intro hResidual
    have hAccept := (bpswSW_spec N).mp (hSW.mpr hResidual)
    exact ⟨fun h => hComposite ((h N).mp (acceptsSW_implies_WW hAccept)),
      fun h => hComposite ((h N).mp hAccept)⟩
  · intro hResidual
    have hAccept := (bpswSS_spec N).mp (hSS.mpr hResidual)
    exact ⟨fun h => hComposite ((h N).mp (acceptsSS_implies_WW hAccept)),
      fun h => hComposite ((h N).mp (acceptsSS_implies_SW hAccept)),
      fun h => hComposite ((h N).mp (acceptsSS_implies_WS hAccept)),
      fun h => hComposite ((h N).mp hAccept)⟩

end BPSW.InertPrefixResidual

#check @BPSW.InertPrefixResidual.inert_prefix_dvd_fib_half_successor
#check @BPSW.InertPrefixResidual.original_bools_iff_inert_prefix_residual
#check @BPSW.InertPrefixResidual.not_correct_of_inert_prefix_residual
#print axioms BPSW.InertPrefixResidual.inert_prefix_dvd_fib_half_successor
#print axioms BPSW.InertPrefixResidual.original_bools_iff_inert_prefix_residual
#print axioms BPSW.InertPrefixResidual.not_correct_of_inert_prefix_residual
