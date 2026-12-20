import BPSW.LucasHalfPeriod
import BPSW.InertPrefixResidual
import Mathlib.Tactic.NormNum.LegendreSymbol

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.SimultaneousNeighbours

private theorem product_cast_of_constant {m : ℕ} {S : Finset ℕ} {c : ZMod m}
    (h : ∀ p ∈ S, (p : ZMod m) = c) : ((∏ p ∈ S, p : ℕ) : ZMod m) = c ^ S.card := by
  rw [Nat.cast_prod]
  calc
    (∏ p ∈ S, (p : ZMod m)) = ∏ _p ∈ S, c := Finset.prod_congr rfl h
    _ = _ := by simp

private theorem prime_three_mod_five_character {p : ℕ} (hp40 : p % 40 = 3) :
    jacobiSym 5 p = -1 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  calc
    jacobiSym 5 p = jacobiSym (p : ℤ) 5 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide : (5 : ℕ) % 4 = 1) hpOdd
    _ = -1 := by
      rw [jacobiSym.mod_left, ← Int.natCast_mod, show p % 5 = 3 by omega]
      norm_num

private theorem product_character_five {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3) :
    jacobiSym 5 (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨hpPrime, hp40⟩ := hPrime p (Finset.mem_insert_self _ _)
    have hTail : ∀ q ∈ S, q.Prime ∧ q % 40 = 3 :=
      fun q hq => hPrime q (Finset.mem_insert_of_mem hq)
    have hTail0 : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (hTail q hq).1.ne_zero)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      jacobiSym.mul_right' 5 hpPrime.ne_zero hTail0, prime_three_mod_five_character hp40,
      ih hTail, pow_succ, mul_comm]

private theorem product_mod_eight {S : Finset ℕ} (hOdd : Odd S.card)
    (hPrime : ∀ p ∈ S, p % 40 = 3) : (∏ p ∈ S, p) % 8 = 3 := by
  have hCasts (p : ℕ) (hp : p ∈ S) : (p : ZMod 8) = 3 := by
    apply ZMod.val_injective
    change p % 8 = 3
    have := hPrime p hp
    omega
  have hPower : (3 : ZMod 8) ^ S.card = 3 := by
    obtain ⟨k, hk⟩ := hOdd
    rw [hk, pow_add, pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]
  exact congrArg ZMod.val ((product_cast_of_constant hCasts).trans hPower)

private theorem prime_two_half_power {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hChar : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hChar] at hEuler
  rw [show (p - 1) / 2 = p / 2 by omega]
  simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm

private theorem prime_first_scalar_stage {p N : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3) (hN8 : N % 8 = 3) (hPred : p - 1 ∣ N - 1) :
    (2 : ZMod p) ^ ((N - 1) / 2) = -1 := by
  have hTwo : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨k, hk⟩ := Nat.div_dvd_div hTwo hPred
  have hOdd : Odd ((N - 1) / 2) := Nat.odd_iff.mpr (by omega)
  rw [hk] at hOdd
  rw [hk, pow_mul, prime_two_half_power hp hp8, (Nat.odd_mul.mp hOdd).2.neg_one_pow]

private theorem prime_second_lucas_stage {p N : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3) (hN8 : N % 8 = 3)
    (hChar : jacobiSym 5 p = -1) (hSucc : p + 1 ∣ N + 1) :
    lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
  let Q : ℤ := -1
  have hp2 : p ≠ 2 := by omega
  have hQ : Q.natAbs.Coprime p := by simp [Q]
  have hJ : jacobiSym (1 - 4 * Q) p = -1 := by simpa [Q] using hChar
  have hRatio := prime_lucasRatio_half_inert hp hp2 Q hQ hJ
  have hQChar : jacobiSym Q p = -1 := by
    dsimp [Q]
    rw [jacobiSym.at_neg_one (hp.odd_of_ne_two hp2), ZMod.χ₄_nat_three_mod_four (by omega)]
  have hMap : algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1)
      (jacobiSym Q p : ZMod p) = -1 := by
    simp only [hQChar, Int.cast_neg, Int.cast_one, map_neg, map_one]
  have hRatioNeg := hRatio.trans hMap
  have hFour : 4 ∣ p + 1 := ⟨(p + 1) / 4, by omega⟩
  obtain ⟨k, hk⟩ := Nat.div_dvd_div hFour hSucc
  have he : Odd ((N + 1) / 4) := Nat.odd_iff.mpr (by omega)
  rw [hk] at he
  have hKOdd := (Nat.odd_mul.mp he).2
  have hIndex : (N + 1) / 2 = ((p + 1) / 2) * k := by
    rw [show (N + 1) / 2 = 2 * ((N + 1) / 4) by omega,
      show (p + 1) / 2 = 2 * ((p + 1) / 4) by omega, hk, Nat.mul_assoc]
  have hV : lucasV (1 : ZMod p) (Q : ZMod p) ((N + 1) / 2) = 0 := by
    apply (lucasV_eq_zero_iff_ratio_pow_eq_neg_one 1 (Q : ZMod p)
      (intCast_isUnit_of_coprime Q p hQ) _).mpr
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [hIndex, pow_mul, hRatioNeg, hKOdd.neg_one_pow]
  simpa only [Q, Int.cast_neg, Int.cast_one] using hV

private theorem prime_product_dvd_int {S : Finset ℕ} {z : ℤ}
    (hPrime : ∀ p ∈ S, Nat.Prime p) (hDiv : ∀ p ∈ S, (p : ℤ) ∣ z) :
    ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z := by
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hNe
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (hPrime p hp) (hPrime q hq)).mpr hNe)
  · exact hDiv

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

/-- Pairwise distinct neighbouring primes synchronize the original scalar
negative stage at depth zero and the Lucas V stage at depth one. -/
theorem simultaneous_neighbours_stages {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hOdd : Odd S.card)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1) :
    InputGuards N 0 ∧
      (N - 1 = 2 * ((N - 1) / 2) ∧ Odd ((N - 1) / 2) ∧
        (2 : ZMod N) ^ ((N - 1) / 2) = -1) ∧
      (N + 1 = 4 * ((N + 1) / 4) ∧ Odd ((N + 1) / 4) ∧
        lucasV (1 : ZMod N) (-1) (2 * ((N + 1) / 4)) = 0) := by
  have hN8 : N % 8 = 3 := hN.symm ▸ product_mod_eight hOdd (fun p hp => (hPrime p hp).2.1)
  have hChar : jacobiSym 5 N = -1 := by
    rw [hN]
    exact (product_character_five (fun p hp => ⟨(hPrime p hp).1, (hPrime p hp).2.1⟩)).trans
      hOdd.neg_one_pow
  have hScalar : (2 : ZMod N) ^ ((N - 1) / 2) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hDiv : N ∣ 2 ^ ((N - 1) / 2) + 1 := by
      apply Int.natCast_dvd_natCast.mp
      nth_rw 1 [hN]
      apply prime_product_dvd_int (fun p hp => (hPrime p hp).1)
      intro p hp
      obtain ⟨hpP, hp40, hpPred, _⟩ := hPrime p hp
      apply Int.natCast_dvd_natCast.mpr
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        prime_first_scalar_stage hpP (by omega) hN8 hpPred, neg_add_cancel]
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hDiv
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
  have hLucas : lucasV (1 : ZMod N) (-1) ((N + 1) / 2) = 0 := by
    have hDiv : (N : ℤ) ∣ lucasV (1 : ℤ) (-1) ((N + 1) / 2) := by
      nth_rw 1 [hN]
      apply prime_product_dvd_int (fun p hp => (hPrime p hp).1)
      intro p hp
      obtain ⟨hpP, hp40, _, hpSucc⟩ := hPrime p hp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [intCast_lucasV, Int.cast_neg, Int.cast_one]
      exact prime_second_lucas_stage hpP (by omega) hN8 (prime_three_mod_five_character hp40) hpSucc
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hDiv
    simpa only [intCast_lucasV, Int.cast_neg, Int.cast_one] using hz
  refine ⟨input_guards_first_five (by omega) (Nat.odd_iff.mpr (by omega)) hChar,
    ⟨by omega, Nat.odd_iff.mpr (by omega), hScalar⟩,
    ⟨by omega, Nat.odd_iff.mpr (by omega), ?_⟩⟩
  simpa only [show (N + 1) / 2 = 2 * ((N + 1) / 4) by omega] using hLucas

private theorem product_composite {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hCard : 3 ≤ S.card)
    (hPrime : ∀ p ∈ S, p.Prime) : ¬ N.Prime := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hT : (S.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp]
    omega)
  obtain ⟨q, hq⟩ := hT
  have hTailPos : 0 < ∏ q ∈ S.erase p, q := Finset.prod_pos
    (fun r hr => (hPrime r (Finset.mem_of_mem_erase hr)).pos)
  have hTail : 1 < ∏ q ∈ S.erase p, q :=
    (hPrime q (Finset.mem_of_mem_erase hq)).one_lt.trans_le
      (Nat.le_of_dvd hTailPos (Finset.dvd_prod_of_mem _ hq))
  rw [hN, ← Finset.mul_prod_erase S (fun q => q) hp]
  exact Nat.not_prime_mul (hPrime p hp).ne_one hTail.ne'

/-- The finite simultaneous-neighbours hypotheses give a composite
acceptance of the literal original SS Boolean. -/
theorem simultaneous_neighbours_bpswSS {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hOdd : Odd S.card) (hCard : 3 ≤ S.card)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1) :
    bpswSS N = true ∧ ¬ N.Prime := by
  obtain ⟨hg, ⟨hNd, hd, hNeg⟩, ⟨hNe, he, hV⟩⟩ :=
    simultaneous_neighbours_stages hN hOdd hPrime
  have hScalar : StrongMR2 N := ⟨1, (N - 1) / 2, by simpa using hNd, hd,
    Or.inr ⟨0, by decide, by simpa only [pow_zero, one_mul] using hNeg⟩⟩
  have hQ : selfridgeQ 0 = -1 := by norm_num [selfridgeQ, selfridgeD]
  have hLucas : StrongLucas N 1 (-1) := ⟨2, (N + 1) / 4, by simpa using hNe, he,
    Or.inr ⟨1, by decide, by simpa only [pow_one] using hV⟩⟩
  exact ⟨(bpswSS_spec N).mpr (Or.inr ⟨0, hg, hScalar,
      by simpa only [hQ, Int.cast_neg, Int.cast_one] using hLucas⟩),
    product_composite hN hCard (fun p hp => (hPrime p hp).1)⟩

/-- One finite witness refutes all four literal Boolean correctness targets. -/
theorem not_correct_bools_of_simultaneous_neighbours {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hOdd : Odd S.card) (hCard : 3 ≤ S.card)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  obtain ⟨hb, hComp⟩ := simultaneous_neighbours_bpswSS hN hOdd hCard hPrime
  have hSS := (bpswSS_spec N).mp hb
  exact ⟨fun h => hComp ((h N).mp ((bpswWW_spec N).mpr (acceptsSS_implies_WW hSS))),
    fun h => hComp ((h N).mp ((bpswSW_spec N).mpr (acceptsSS_implies_SW hSS))),
    fun h => hComp ((h N).mp ((bpswWS_spec N).mpr (acceptsSS_implies_WS hSS))),
    fun h => hComp ((h N).mp hb)⟩

private theorem neighbours_dvd_half_square {a : ℕ} (ha : Nat.Prime a) (ha40 : a % 40 = 3) :
    a - 1 ∣ (a ^ 2 - 1) / 2 ∧ a + 1 ∣ (a ^ 2 - 1) / 2 := by
  have hFactor : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha.one_lt.le
    rw [Nat.add_sub_cancel_left]
    ring
  have hMinus : 2 ∣ a - 1 := ⟨(a - 1) / 2, by omega⟩
  have hPlus : 2 ∣ a + 1 := ⟨(a + 1) / 2, by omega⟩
  constructor
  · rw [hFactor, Nat.mul_div_assoc _ hPlus]
    exact dvd_mul_right _ _
  · rw [hFactor, Nat.mul_comm (a - 1) (a + 1), Nat.mul_div_assoc _ hMinus]
    exact dvd_mul_right _ _

/-- The neutral product in the finite construction makes the enlarged
set odd and transfers both neighbouring divisibilities to its product. -/
theorem starter_neighbour_hypotheses {a : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD (a ^ 2 - 1) / 2]) :
    let S := insert a J
    let N := a * ∏ p ∈ J, p
    Odd S.card ∧ 3 ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  let B := ∏ p ∈ J, p
  let N := a * B
  change Odd (insert a J).card ∧ 3 ≤ (insert a J).card ∧
    ∀ p ∈ insert a J, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1
  obtain ⟨haMinus, haPlus⟩ := neighbours_dvd_half_square ha ha40
  have hBminus : B ≡ 1 [MOD a - 1] := hNeutral.of_dvd haMinus
  have hBplus : B ≡ 1 [MOD a + 1] := hNeutral.of_dvd haPlus
  have h4 : 4 ∣ a + 1 := ⟨(a + 1) / 4, by omega⟩
  have hB4 : B ≡ 1 [MOD 4] := hBplus.of_dvd h4
  have hCasts (p : ℕ) (hp : p ∈ J) : (p : ZMod 4) = -1 := by
    have hp40 := (hPrime p hp).2.1
    have hpCast : (p : ZMod 4) = ((3 : ℕ) : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    exact hpCast.trans (by decide)
  have hBCast : (B : ZMod 4) = (-1 : ZMod 4) ^ J.card := product_cast_of_constant hCasts
  have hBOne : (B : ZMod 4) = 1 :=
    (ZMod.natCast_eq_natCast_iff B 1 4).mpr hB4
  have hEven : Even J.card := by
    rcases Nat.even_or_odd J.card with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hBCast
      exact ((by decide : (-1 : ZMod 4) ≠ 1) (hBCast.symm.trans hBOne)).elim
  have hJpos := Finset.card_pos.mpr hJ
  have hCard := Finset.card_insert_of_notMem haJ
  have hCardOdd : Odd (insert a J).card := Nat.odd_iff.mpr (by
    have := Nat.even_iff.mp hEven
    omega)
  have hCardThree : 3 ≤ (insert a J).card := by have := Nat.even_iff.mp hEven; omega
  have hBpos : 0 < B := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNpos : 0 < N := Nat.mul_pos ha.pos hBpos
  have hMinusCong : N - 1 ≡ a - 1 [MOD a - 1] := by
    have hh : N ≡ a [MOD a - 1] := by simpa only [N, mul_one] using hBminus.mul_left a
    exact hh.sub hNpos ha.pos (Nat.ModEq.refl 1)
  have hPlusCong : N + 1 ≡ a + 1 [MOD a + 1] := by
    simpa only [N, mul_one] using (hBplus.mul_left a).add_right 1
  have hMinusN := (hMinusCong.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hPlusN := (hPlusCong.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  refine ⟨hCardOdd, hCardThree, ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpJ
  · exact ⟨ha, ha40, hMinusN, hPlusN⟩
  · obtain ⟨hP, hp40, hpMinus, hpPlus⟩ := hPrime p hpJ
    exact ⟨hP, hp40, hpMinus.trans hMinusN, hpPlus.trans hPlusN⟩

/-- A nonempty neutral subset with the starter conditions gives an original
SS composite acceptance at its product with the additional prime. -/
theorem starter_neighbours_bpswSS {a : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD (a ^ 2 - 1) / 2]) :
    bpswSS (a * ∏ p ∈ J, p) = true ∧ ¬ (a * ∏ p ∈ J, p).Prime := by
  obtain ⟨hOdd, hCard, hS⟩ := starter_neighbour_hypotheses ha ha40 haJ hJ hPrime hNeutral
  have hN : a * (∏ p ∈ J, p) = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  exact simultaneous_neighbours_bpswSS hN hOdd hCard hS

end BPSW.SimultaneousNeighbours

#check @BPSW.SimultaneousNeighbours.simultaneous_neighbours_stages
#check @BPSW.SimultaneousNeighbours.simultaneous_neighbours_bpswSS
#check @BPSW.SimultaneousNeighbours.not_correct_bools_of_simultaneous_neighbours
#print axioms BPSW.SimultaneousNeighbours.simultaneous_neighbours_stages
#print axioms BPSW.SimultaneousNeighbours.simultaneous_neighbours_bpswSS
#print axioms BPSW.SimultaneousNeighbours.not_correct_bools_of_simultaneous_neighbours
#check @BPSW.SimultaneousNeighbours.starter_neighbour_hypotheses
#check @BPSW.SimultaneousNeighbours.starter_neighbours_bpswSS
#print axioms BPSW.SimultaneousNeighbours.starter_neighbour_hypotheses
#print axioms BPSW.SimultaneousNeighbours.starter_neighbours_bpswSS
