import BPSW.FibonacciQuotientRank
import BPSW.LucasPellSquareRoot
import BPSW.PrimeLucas

set_option Elab.async false
set_option maxHeartbeats 1500000

namespace BPSW.InertPrimeResidual

open FibonacciQuotientRank (cast_fib_eq_lucasU)

private theorem half_successor {n : ℕ} (h4 : n % 4 = 1) :
    n + 1 = 2 * ((n + 1) / 2) := by omega

private theorem odd_half_successor {n : ℕ} (h4 : n % 4 = 1) :
    Odd ((n + 1) / 2) := Nat.odd_iff.mpr (by omega)

private theorem odd_of_mod_four {n : ℕ} (h4 : n % 4 = 1) : Odd n :=
  Nat.odd_iff.mpr (by omega)

/-- An odd terminal Lucas stage at an inert prime would make 5 a square. -/
theorem inert_prime_no_odd_lucasV {p e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hChar : jacobiSym 5 p = -1) (he : Odd e) : lucasV (1 : ZMod p) (-1) e ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro hz
    have hLe := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff 4 p).mp hz)
    have hMin := hp.two_le
    omega
  intro hV
  let u := lucasU (1 : ZMod p) (-1) e
  have hPell := lucas_pell_identity (1 : ZMod p) (-1) e
  rw [hV, he.neg_one_pow] at hPell
  have hU : (5 : ZMod p) * u ^ 2 = 4 := by
    dsimp [u]
    linear_combination -hPell
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hU
    exact h4 hU.symm
  have hLeg : legendreSym p 5 = -1 := (jacobiSym.legendreSym.to_jacobiSym p 5).trans hChar
  apply (legendreSym.eq_neg_one_iff p).mp hLeg
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(2 : ZMod p) / u, ?_⟩
  rw [div_pow, show (2 : ZMod p) ^ 2 = 4 by ring]
  apply (eq_div_iff (pow_ne_zero _ hu0)).mpr
  simpa only [Int.cast_ofNat] using hU

/-- At first discriminant five, an inert prime 1 modulo 4 divides the
Fibonacci term at half its successor. -/
theorem inert_prime_fibonacci_half_successor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hChar : jacobiSym 5 p = -1) : p ∣ Nat.fib ((p + 1) / 2) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hJ : jacobiSym (1 - 4 * (-1)) p = -1 := by
    norm_num
    exact hChar
  have hOrd := prime_ordinaryLucas_of_jacobi hp (by omega : p ≠ 2) (-1) hJ
  unfold OrdinaryLucas at hOrd
  rw [Int.cast_neg, Int.cast_one, half_successor hp4, lucasU_double] at hOrd
  have hV := inert_prime_no_odd_lucasV hp hp4 hChar (odd_half_successor hp4)
  have hU := (mul_eq_zero.mp hOrd).resolve_right hV
  rw [← cast_fib_eq_lucasU, ZMod.natCast_eq_zero_iff] at hU
  exact hU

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

private theorem residual_divisibility {N p C n : ℕ} (hNC : N = p * C)
    (hCop : p.Coprime C) (hp : p ∣ Nat.fib n) :
    lucasU (1 : ZMod N) (-1) n = 0 ↔ C ∣ Nat.fib n := by
  rw [← cast_fib_eq_lucasU, ZMod.natCast_eq_zero_iff, hNC]
  exact ⟨fun h => (dvd_mul_left C p).trans h, fun h => hCop.mul_dvd_of_dvd_of_dvd hp h⟩

/-- The fixed inert prime is paid at the odd Lucas stage. The original
tests then retain exactly the indicated Fibonacci conditions at C. -/
theorem original_bools_iff_inert_prime_residual {N p C : ℕ}
    (hNC : N = p * C) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hChar : jacobiSym 5 p = -1) (hC : 0 < C) (hCop : p.Coprime C)
    (hCPeriod : C ≡ 1 [MOD p + 1]) (hC4 : C ≡ 1 [MOD 4])
    (hC5 : C ≡ 1 [MOD 5]) (hScalar : StrongMR2 N) :
    (bpswWW N = true ↔ C ∣ Nat.fib (N + 1)) ∧
      (bpswSW N = true ↔ C ∣ Nat.fib (N + 1)) ∧
      (bpswWS N = true ↔ C ∣ Nat.fib ((N + 1) / 2)) ∧
      (bpswSS N = true ↔ C ∣ Nat.fib ((N + 1) / 2)) := by
  have hC4' : C % 4 = 1 := hC4
  have hN4 : N % 4 = 1 := by rw [hNC, Nat.mul_mod, hp4, hC4']
  have hpN : p ∣ N := hNC.symm ▸ dvd_mul_right p C
  have hNCong : N + 1 ≡ p + 1 [MOD p + 1] := by
    rw [hNC]
    simpa only [mul_one] using (hCPeriod.mul_left p).add_right 1
  have hDvd : p + 1 ∣ N + 1 := (hNCong.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hIndex : (p + 1) / 2 ∣ (N + 1) / 2 :=
    Nat.div_dvd_div (⟨(p + 1) / 2, half_successor hp4⟩ : 2 ∣ p + 1) hDvd
  have hFibHalf := (inert_prime_fibonacci_half_successor hp hp4 hChar).trans (Nat.fib_dvd _ _ hIndex)
  have hHalfDvd : (N + 1) / 2 ∣ N + 1 :=
    ⟨2, (half_successor hN4).trans (Nat.mul_comm _ _)⟩
  have hFibFull := hFibHalf.trans (Nat.fib_dvd _ _ hHalfDvd)
  have hJacC : jacobiSym 5 C = 1 := by
    have hRec : jacobiSym 5 C = jacobiSym (C : ℤ) 5 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide : (5 : ℕ) % 4 = 1)
        (odd_of_mod_four hC4')
    have hCong : (C : ℤ) % 5 = (1 : ℤ) % 5 := by
      change C % 5 = 1 % 5 at hC5
      exact_mod_cast hC5
    exact hRec.trans ((jacobiSym.mod_left' hCong).trans (by norm_num))
  have hJacN : jacobiSym 5 N = -1 := by
    rw [hNC, jacobiSym.mul_right' 5 hp.ne_zero hC.ne', hChar, hJacC, mul_one]
  have hN3 : 3 ≤ N := calc
    3 ≤ p := by have := hp.two_le; omega
    _ ≤ p * C := Nat.le_mul_of_pos_right _ hC
    _ = N := hNC.symm
  have hg := input_guards_first_five hN3 (odd_of_mod_four hN4) hJacN
  have hOrd : OrdinaryLucas N 1 (-1) ↔ C ∣ Nat.fib (N + 1) :=
    residual_divisibility hNC hCop hFibFull
  have hStrong := (strong_five_iff_half_U hN4 hp hp4 hChar hpN).trans
    (residual_divisibility hNC hCop hFibHalf)
  have hF := strongMR2_implies_fermat2 hScalar
  exact ⟨(bpswWW_spec N).trans ((guarded_iff_first_five (native := OrdinaryLucas) hg hF).trans hOrd),
    (bpswSW_spec N).trans ((guarded_iff_first_five (native := OrdinaryLucas) hg hScalar).trans hOrd),
    (bpswWS_spec N).trans ((guarded_iff_first_five (native := StrongLucas) hg hF).trans hStrong),
    (bpswSS_spec N).trans ((guarded_iff_first_five (native := StrongLucas) hg hScalar).trans hStrong)⟩

/-- A nontrivial complementary witness satisfying the odd Fibonacci stage
gives a composite acceptance for every original test. -/
theorem not_correct_of_exists_inert_prime_residual
    (h : ∃ p C : ℕ, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ 1 < C ∧
      p.Coprime C ∧ C ≡ 1 [MOD p + 1] ∧ C ≡ 1 [MOD 4] ∧ C ≡ 1 [MOD 5] ∧
      StrongMR2 (p * C) ∧ C ∣ Nat.fib ((p * C + 1) / 2)) :
    ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW ∧ ¬ Correct AcceptsWS ∧ ¬ Correct AcceptsSS := by
  obtain ⟨p, C, hp, hp4, hChar, hC, hCop, hPeriod, hC4, hC5, hScalar, hFib⟩ := h
  obtain ⟨_, _, _, hSS⟩ := original_bools_iff_inert_prime_residual rfl hp hp4 hChar
    (zero_lt_one.trans hC) hCop hPeriod hC4 hC5 hScalar
  have hAccept := (bpswSS_spec (p * C)).mp (hSS.mpr hFib)
  have hComposite : ¬ (p * C).Prime := Nat.not_prime_mul hp.ne_one hC.ne'
  exact ⟨fun hc => hComposite ((hc _).mp (acceptsSS_implies_WW hAccept)),
    fun hc => hComposite ((hc _).mp (acceptsSS_implies_SW hAccept)),
    fun hc => hComposite ((hc _).mp (acceptsSS_implies_WS hAccept)),
    fun hc => hComposite ((hc _).mp hAccept)⟩

/-- A nontrivial complementary witness satisfying the ordinary Fibonacci
condition gives a composite acceptance for both weak Lucas rows. -/
theorem not_correct_weak_of_exists_inert_prime_residual
    (h : ∃ p C : ℕ, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ 1 < C ∧
      p.Coprime C ∧ C ≡ 1 [MOD p + 1] ∧ C ≡ 1 [MOD 4] ∧ C ≡ 1 [MOD 5] ∧
      StrongMR2 (p * C) ∧ C ∣ Nat.fib (p * C + 1)) :
    ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW := by
  obtain ⟨p, C, hp, hp4, hChar, hC, hCop, hPeriod, hC4, hC5, hScalar, hFib⟩ := h
  obtain ⟨_, hSW, _, _⟩ := original_bools_iff_inert_prime_residual rfl hp hp4 hChar
    (zero_lt_one.trans hC) hCop hPeriod hC4 hC5 hScalar
  have hAccept := (bpswSW_spec (p * C)).mp (hSW.mpr hFib)
  have hComposite : ¬ (p * C).Prime := Nat.not_prime_mul hp.ne_one hC.ne'
  exact ⟨fun hc => hComposite ((hc _).mp (acceptsSW_implies_WW hAccept)),
    fun hc => hComposite ((hc _).mp hAccept)⟩

end BPSW.InertPrimeResidual

#check @BPSW.InertPrimeResidual.inert_prime_no_odd_lucasV
#check @BPSW.InertPrimeResidual.inert_prime_fibonacci_half_successor
#check @BPSW.InertPrimeResidual.original_bools_iff_inert_prime_residual
#check @BPSW.InertPrimeResidual.not_correct_of_exists_inert_prime_residual
#print axioms BPSW.InertPrimeResidual.inert_prime_no_odd_lucasV
#print axioms BPSW.InertPrimeResidual.inert_prime_fibonacci_half_successor
#print axioms BPSW.InertPrimeResidual.original_bools_iff_inert_prime_residual
#print axioms BPSW.InertPrimeResidual.not_correct_of_exists_inert_prime_residual
#check @BPSW.InertPrimeResidual.not_correct_weak_of_exists_inert_prime_residual
#print axioms BPSW.InertPrimeResidual.not_correct_weak_of_exists_inert_prime_residual
