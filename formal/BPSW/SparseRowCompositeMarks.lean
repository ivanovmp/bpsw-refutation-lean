import BPSW.SparseRow
import BPSW.LucasTerminalCharacter

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.SparseRowCompositeMarks

/-- The two selector indices and their parameters in the original order. -/
theorem selector_neg_fifteen_and_neg_seven :
    selfridgeD 5 = -15 ∧ selfridgeQ 5 = 4 ∧ selfridgeD 1 = -7 ∧ selfridgeQ 1 = 2 := by
  decide

/-- When the omitted part and the paid part are coprime, the missing
condition is divisibility by the common part of the mark and true period. -/
theorem period_dvd_iff_gcd_mark_dvd {m R H T : ℕ}
    (hPeriod : H ∣ m) (hR : R ∣ m) (hCoprime : R.Coprime (m / R)) (hPaid : m / R ∣ T) :
    H ∣ T ↔ Nat.gcd R H ∣ T := by
  refine ⟨fun h => (Nat.gcd_dvd_right R H).trans h, fun h => ?_⟩
  have hh : H ∣ R * (m / R) := by rwa [Nat.mul_div_cancel' hR]
  have hSplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := H) hCoprime).mpr hh
  have hCo : (Nat.gcd H R).Coprime (Nat.gcd H (m / R)) := hCoprime.gcd_both H H
  rw [← hSplit]
  exact hCo.mul_dvd_of_dvd_of_dvd (by rwa [Nat.gcd_comm H R])
    ((Nat.gcd_dvd_right H (m / R)).trans hPaid)

private theorem binary_depth_of_negative_character {p s d : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hpChar : jacobiSym 2 p = -1)
    (hShape : p - 1 = 2 ^ (s + 1) * d) (hd : Odd d) :
    (orderOf (2 : ZMod p)).factorization 2 = s + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hpChar] at hEuler
  have hSplit : p - 1 = (2 ^ s * d) * 2 := by rw [hShape, pow_succ]; ring
  have hIndex : p / 2 = 2 ^ s * d := by have := Nat.odd_iff.mp hpOdd; omega
  have hNeg : ((2 : ZMod p) ^ d) ^ (2 ^ s) = -1 := by
    rw [← pow_mul, Nat.mul_comm d, ← hIndex]
    simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm
  have hOrder : orderOf ((2 : ZMod p) ^ d) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow (p := 2)
    · rw [hNeg]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hNeg]
      ring
  have hF : (2 : ZMod p) ^ (2 ^ (s + 1) * d) = 1 := by
    rw [← hShape]
    exact prime_implies_fermat2 hp hp2
  have hDepth := orderOf_odd_power_twoPart (2 : ZMod p) hd hF
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (hDepth.symm.trans hOrder)

private theorem two_depth_of_dvd_not_next {n l : ℕ} (hn : n ≠ 0)
    (hDvd : 2 ^ l ∣ n) (hNot : ¬ 2 ^ (l + 1) ∣ n) : n.factorization 2 = l := by
  have hLo := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hDvd
  have hHi := mt (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hNot
  omega

private theorem discriminant_coprime {p : ℕ} (hp : p.Prime) (Q : ℤ)
    (hInert : jacobiSym (1 - 4 * Q) p = -1) : (1 - 4 * Q).natAbs.Coprime p := by
  change (1 - 4 * Q).natAbs.gcd p = 1
  by_contra hb
  have hb' : (1 - 4 * Q).gcd p ≠ 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hb
  have hh := jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero, hb'⟩
  rw [hInert] at hh
  norm_num at hh

/-- At the inert primes of the minus-fifteen family, the scalar order has
two factors of two and the Lucas rank is odd. -/
theorem neg_fifteen_prime_period_depths {p : ℕ}
    (hp : Nat.Prime p) (hp8 : p % 8 = 5) (hpChar : jacobiSym (-15) p = -1)
    (hQ : (4 : ℤ).natAbs.Coprime p) :
    (orderOf (2 : ZMod p)).factorization 2 = 2 ∧
      (lucasRankMod 1 4 p hQ).factorization 2 = 0 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp2 : p ≠ 2 := by omega
  have hTwo : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hFull : p - 1 = 2 ^ (1 + 1) * ((p - 1) / 4) := by norm_num; omega
  have hd : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
  refine ⟨binary_depth_of_negative_character hp hpOdd hTwo hFull hd, ?_⟩
  have hInert : jacobiSym (1 - 4 * (4 : ℤ)) p = -1 := by simpa using hpChar
  have hD := discriminant_coprime hp 4 hInert
  have hLt := (prime_Q_character_one_iff_rank_twoPart_lt hp hp2 4 hQ hD).mp
    (jacobiSym.at_four hpOdd)
  have hIndex : lucasPrimeIndex 4 p = p + 1 := by norm_num [lucasPrimeIndex, hpChar]
  have hOne : (p + 1).factorization 2 = 1 := by
    apply two_depth_of_dvd_not_next (by omega)
    · norm_num
      omega
    · norm_num
      omega
  rw [hIndex, hOne] at hLt
  omega

/-- At the inert primes of the minus-seven family, the scalar order has
one factor of two and the Lucas rank has two. -/
theorem neg_seven_prime_period_depths {p : ℕ}
    (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hpChar : jacobiSym (-7) p = -1)
    (hQ : (2 : ℤ).natAbs.Coprime p) :
    (orderOf (2 : ZMod p)).factorization 2 = 1 ∧
      (lucasRankMod 1 2 p hQ).factorization 2 = 2 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp2 : p ≠ 2 := by omega
  have hTwo : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hFull : p - 1 = 2 ^ (0 + 1) * ((p - 1) / 2) := by norm_num; omega
  have hd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  refine ⟨binary_depth_of_negative_character hp hpOdd hTwo hFull hd, ?_⟩
  have hInert : jacobiSym (1 - 4 * (2 : ℤ)) p = -1 := by simpa using hpChar
  have hD := discriminant_coprime hp 2 hInert
  have hEq := (prime_Q_character_neg_one_iff_rank_twoPart_eq hp hp2 2 hQ hD).mp hTwo
  have hIndex : lucasPrimeIndex 2 p = p + 1 := by norm_num [lucasPrimeIndex, hpChar]
  have hTwoDepth : (p + 1).factorization 2 = 2 := by
    apply two_depth_of_dvd_not_next (by omega)
    · norm_num
      omega
    · norm_num
      omega
  rwa [hIndex, hTwoDepth] at hEq

private theorem lucas_period_dvd_successor {p : ℕ} (Q : ℤ) (hp : Nat.Prime p) (hpOdd : Odd p)
    (hQ : Q.natAbs.Coprime p) (hInert : jacobiSym (1 - 4 * Q) p = -1) :
    lucasRankMod 1 Q p hQ ∣ p + 1 := by
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q p (Nat.coprime_two_left.mpr hpOdd) hQ _).mp
  simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 Q hInert

private theorem squarefree_ordinary_iff_periods {N : ℕ} (Q : ℤ)
    (hSq : Squarefree N) (hOdd : Odd N) (hQ : Q.natAbs.Coprime N) :
    OrdinaryLucas N 1 (Q : ZMod N) ↔ ∀ (p : ℕ) (_hp : p.Prime) (hpN : p ∣ N),
      lucasRankMod 1 Q p (hQ.of_dvd_right hpN) ∣ N + 1 := by
  have hRank (p : ℕ) (hpN : p ∣ N) : lucasU (1 : ZMod p) (Q : ZMod p) (N + 1) = 0 ↔
      lucasRankMod 1 Q p (hQ.of_dvd_right hpN) ∣ N + 1 := by
    simpa only [Int.cast_one] using lucasU_mod_eq_zero_iff_rank_dvd 1 Q p
      (Nat.coprime_two_left.mpr (hOdd.of_dvd_nat hpN)) (hQ.of_dvd_right hpN) (N + 1)
  constructor
  · intro h p _ hpN
    change lucasU (1 : ZMod N) (Q : ZMod N) (N + 1) = 0 at h
    have hh := congrArg (ZMod.castHom hpN (ZMod p)) h
    exact (hRank p hpN).mp (by simpa only [map_lucasU, map_one, map_intCast, map_zero] using hh)
  · intro h
    have hFac := (Nat.prod_primeFactors_of_squarefree hSq).symm
    have hLocal (p : ℕ) (hp : p ∈ N.primeFactors) :
        ((lucasU (1 : ℤ) Q (N + 1) : ℤ) : ZMod p) = 0 := by
      obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      simpa only [intCast_lucasU, Int.cast_one] using
        (hRank p hpN).mpr (h p hpPrime hpN)
    have hCast (w : ℤ) (hw : ∀ p ∈ N.primeFactors, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
      hFac.symm ▸ intCast_zero_of_distinct_primes _ w (fun p hp => (Nat.mem_primeFactors.mp hp).1) hw
    have hZero := hCast (lucasU (1 : ℤ) Q (N + 1)) hLocal
    simpa only [intCast_lucasU, Int.cast_one, OrdinaryLucas] using hZero

private theorem original_bools_of_common_period_depths {N k : ℕ} {Q : ℤ}
    (hg : InputGuards N k) (hParam : selfridgeQ k = Q) (hQ : Q.natAbs.Coprime N)
    (hBase : BasePrimeTwoAdicConditions N) (hLucas : LucasPrimeTwoAdicConditions N 1 Q hQ) :
    (bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (Q : ZMod N)) ∧
      (bpswSS N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (Q : ZMod N)) := by
  have hN3 := hg.1
  have hWW : bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (Q : ZMod N) := by
    constructor
    · intro h
      rcases (bpswWW_spec N).mp h with hTwo | ⟨l, hg', hF, hL⟩
      · omega
      · have hSel := selected_unique hg'.2.2.2.1 hg.2.2.2.1
        subst l
        exact ⟨hF, hParam ▸ hL⟩
    · rintro ⟨hF, hL⟩
      exact (bpswWW_spec N).mpr (Or.inr ⟨k, hg, hF, hParam.symm ▸ hL⟩)
  refine ⟨hWW, ?_⟩
  constructor
  · exact fun h => hWW.mp ((bpswWW_spec N).mpr (acceptsSS_implies_WW ((bpswSS_spec N).mp h)))
  · rintro ⟨hF, hL⟩
    have hParamDepth : LucasPrimeTwoAdicConditions N 1 (selfridgeQ k) hg.2.2.2.2 :=
      hParam.symm ▸ hLucas
    exact (bpswSS_iff_ordinary_and_prime_twoAdic N).mpr
      (Or.inr ⟨k, hg, hF, hParam.symm ▸ hL, hBase, hParamDepth⟩)

/-- The actual minus-fifteen selector with full predecessors and coprime
successor marks gives strong MR2. Both original Booleans are equivalent
to paying the common parts of the marks and the local ranks. -/
theorem neg_fifteen_sparse_successor_iff {N : ℕ} (R : ℕ → ℕ)
    (hg : InputGuards N 5) (hSq : Squarefree N) (hN8 : N % 8 = 5)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 5 ∧ jacobiSym (-15) p = -1)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p + 1) / R p ∣ N + 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → R p ∣ p + 1 ∧ (R p).Coprime ((p + 1) / R p)) :
    let hQ : (4 : ℤ).natAbs.Coprime N := by
      simpa only [selector_neg_fifteen_and_neg_seven.2.1] using hg.2.2.2.2
    let Paid := ∀ (p : ℕ) (_hp : p.Prime) (hpN : p ∣ N),
      Nat.gcd (R p) (lucasRankMod 1 4 p (hQ.of_dvd_right hpN)) ∣ N + 1
    StrongMR2 N ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid) := by
  have hParam := selector_neg_fifteen_and_neg_seven.2.1
  have hQ : (4 : ℤ).natAbs.Coprime N := by simpa only [hParam] using hg.2.2.2.2
  let Paid := ∀ (p : ℕ) (_hp : p.Prime) (hpN : p ∣ N),
    Nat.gcd (R p) (lucasRankMod 1 4 p (hQ.of_dvd_right hpN)) ∣ N + 1
  change StrongMR2 N ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid)
  have hN1 : 1 < N := by omega
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  have hBase : BasePrimeTwoAdicConditions N :=
    ⟨2, fun p hp hpN => (neg_fifteen_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).1⟩
  have hLucas : LucasPrimeTwoAdicConditions N 1 4 hQ :=
    ⟨0, fun p hp hpN => (neg_fifteen_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).2⟩
  have hF : Fermat2 N := (SparseRow.squarefree_weak_rows_iff_periods hSq hNOdd).1.mpr
    (fun p hp hpN => (orderOf_dvd_of_pow_eq_one
      (prime_implies_fermat2 hp ((hNOdd.of_dvd_nat hpN).ne_two_of_dvd_nat (dvd_refl _)))).trans
        (hPred p hp hpN))
  have hMarks : OrdinaryLucas N 1 ((4 : ℤ) : ZMod N) ↔ Paid := by
    rw [squarefree_ordinary_iff_periods 4 hSq hNOdd hQ]
    unfold Paid
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply forall_congr'
    intro hpN
    have hInert : jacobiSym (1 - 4 * (4 : ℤ)) p = -1 := by simpa using (hPrime p hp hpN).2
    obtain ⟨hDiv, hCop⟩ := hMark p hp hpN
    exact period_dvd_iff_gcd_mark_dvd (lucas_period_dvd_successor 4 hp (hNOdd.of_dvd_nat hpN)
      (hQ.of_dvd_right hpN) hInert) hDiv hCop (hPaid p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_of_common_period_depths hg hParam hQ hBase hLucas
  have hStrong := (strongMR2_iff_fermat2_and_prime_twoAdic hN1 hNOdd).mpr ⟨hF, hBase⟩
  have hCombined := (and_iff_right hF).trans hMarks
  exact ⟨hStrong, hWW.trans hCombined, hSS.trans hCombined⟩

/-- The actual minus-seven selector with full successors and coprime
predecessor marks gives strong Lucas. Both original Booleans are
equivalent to paying the common parts of the marks and scalar orders. -/
theorem neg_seven_sparse_predecessor_iff {N : ℕ} (R : ℕ → ℕ)
    (hg : InputGuards N 1) (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym (-7) p = -1)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p - 1) / R p ∣ N - 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → R p ∣ p - 1 ∧ (R p).Coprime ((p - 1) / R p)) :
    let Paid := ∀ p : ℕ, p.Prime → p ∣ N → Nat.gcd (R p) (orderOf (2 : ZMod p)) ∣ N - 1
    StrongLucas N 1 (2 : ZMod N) ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid) := by
  have hParam := selector_neg_fifteen_and_neg_seven.2.2.2
  have hQ : (2 : ℤ).natAbs.Coprime N := by simpa only [hParam] using hg.2.2.2.2
  let Paid := ∀ p : ℕ, p.Prime → p ∣ N → Nat.gcd (R p) (orderOf (2 : ZMod p)) ∣ N - 1
  change StrongLucas N 1 (2 : ZMod N) ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid)
  have hN1 : 1 < N := by omega
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  have hBase : BasePrimeTwoAdicConditions N :=
    ⟨1, fun p hp hpN => (neg_seven_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).1⟩
  have hLucas : LucasPrimeTwoAdicConditions N 1 2 hQ :=
    ⟨2, fun p hp hpN => (neg_seven_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).2⟩
  have hL : OrdinaryLucas N 1 ((2 : ℤ) : ZMod N) :=
    (squarefree_ordinary_iff_periods 2 hSq hNOdd hQ).mpr (fun p hp hpN => by
      have hInert : jacobiSym (1 - 4 * (2 : ℤ)) p = -1 := by simpa using (hPrime p hp hpN).2
      exact (lucas_period_dvd_successor 2 hp (hNOdd.of_dvd_nat hpN)
        (hQ.of_dvd_right hpN) hInert).trans (hSucc p hp hpN))
  have hMarks : Fermat2 N ↔ Paid := by
    rw [(SparseRow.squarefree_weak_rows_iff_periods hSq hNOdd).1]
    unfold Paid
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hpN
    have hp2 := (hNOdd.of_dvd_nat hpN).ne_two_of_dvd_nat (dvd_refl p)
    obtain ⟨hDiv, hCop⟩ := hMark p hp hpN
    exact period_dvd_iff_gcd_mark_dvd
      (orderOf_dvd_of_pow_eq_one (prime_implies_fermat2 hp hp2)) hDiv hCop (hPaid p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_of_common_period_depths hg hParam hQ hBase hLucas
  have hStrong : StrongLucas N 1 (2 : ZMod N) := by
    simpa only [Int.cast_one, Int.cast_ofNat] using
      (strongLucas_iff_ordinary_and_prime_twoAdic hN1 hNOdd 1 2 hQ).mpr
        ⟨by simpa only [Int.cast_one] using hL, hLucas⟩
  have hCombined := (and_iff_left hL).trans hMarks
  exact ⟨hStrong, hWW.trans hCombined, hSS.trans hCombined⟩

end BPSW.SparseRowCompositeMarks

#check @BPSW.SparseRowCompositeMarks.selector_neg_fifteen_and_neg_seven
#check @BPSW.SparseRowCompositeMarks.period_dvd_iff_gcd_mark_dvd
#check @BPSW.SparseRowCompositeMarks.neg_fifteen_prime_period_depths
#check @BPSW.SparseRowCompositeMarks.neg_seven_prime_period_depths
#check @BPSW.SparseRowCompositeMarks.neg_fifteen_sparse_successor_iff
#check @BPSW.SparseRowCompositeMarks.neg_seven_sparse_predecessor_iff
#print axioms BPSW.SparseRowCompositeMarks.selector_neg_fifteen_and_neg_seven
#print axioms BPSW.SparseRowCompositeMarks.period_dvd_iff_gcd_mark_dvd
#print axioms BPSW.SparseRowCompositeMarks.neg_fifteen_prime_period_depths
#print axioms BPSW.SparseRowCompositeMarks.neg_seven_prime_period_depths
#print axioms BPSW.SparseRowCompositeMarks.neg_fifteen_sparse_successor_iff
#print axioms BPSW.SparseRowCompositeMarks.neg_seven_sparse_predecessor_iff
