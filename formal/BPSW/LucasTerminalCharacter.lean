import BPSW.LucasHalfPeriod
import Mathlib.Data.Nat.Factorization.Induction

/-!
The archived terminal-stage character law. Multiplicative induction
retains every prime multiplicity; no parity of distinct-prime count is
substituted for the weighted Jacobi product.
-/

namespace BPSW

open QuadraticAlgebra

set_option maxHeartbeats 3000000

theorem dvd_half_iff_twoPart_lt {z L : ℕ} (hz : 0 < z) (hL : 0 < L)
    (h2L : 2 ∣ L) (hzL : z ∣ L) :
    z ∣ L / 2 ↔ z.factorization 2 < L.factorization 2 := by
  obtain ⟨c, hc⟩ := hzL
  have hcn : c ≠ 0 := by intro hh; rw [hc, hh, mul_zero] at hL; omega
  rw [Nat.dvd_div_iff_mul_dvd h2L, hc, Nat.mul_comm 2 z, Nat.mul_dvd_mul_iff_left hz]
  rw [Nat.factorization_mul hz.ne' hcn, Finsupp.add_apply]
  rw [Nat.prime_two.dvd_iff_one_le_factorization hcn]
  omega

/-- The half-period scalar is +1 precisely when the real rank loses one
factor of two from the prime Lucas index. -/
theorem prime_Q_character_one_iff_rank_twoPart_lt {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    jacobiSym Q p = 1 ↔
      (lucasRankMod 1 Q p hQ).factorization 2 < (lucasPrimeIndex Q p).factorization 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ)
  have hrank : lucasRankMod 1 Q p hQ = orderOf g := by
    unfold lucasRankMod
    rw [Int.cast_one]
    rfl
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  have hindex : ((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat = lucasPrimeIndex Q p := by
    rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
    · simp only [hplus, lucasPrimeIndex, if_pos]
      omega
    · simp only [hminus, lucasPrimeIndex, show (-1 : ℤ) ≠ 1 by decide, if_false]
      omega
  have hLp : 0 < lucasPrimeIndex Q p := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have h2L : 2 ∣ lucasPrimeIndex Q p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    unfold lucasPrimeIndex
    split <;> omega
  have hhalf := prime_lucasRatio_half_period hp hp2 Q hQ hD
  rw [hindex] at hhalf
  have hzL := prime_lucasRank_dvd_primeIndex hp hp2 Q hQ hD
  rw [← dvd_half_iff_twoPart_lt (lucasRankMod_pos 1 Q p hp.ne_zero hQ) hLp h2L hzL]
  rw [hrank]
  constructor
  · intro hchi
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa only [g, hchi, Int.cast_one, map_one, Units.val_one,
      Units.val_pow_eq_pow_val] using hhalf
  · intro hd
    have hpow : g ^ (lucasPrimeIndex Q p / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hscalar : (jacobiSym Q p : ZMod p) = 1 := by
      apply QuadraticAlgebra.algebraMap_injective (a := -(Q : ZMod p)) (b := (1 : ZMod p))
      rw [map_one]
      change algebraMap (ZMod p) A (jacobiSym Q p : ZMod p) = 1
      rw [← hhalf]
      change (g ^ (lucasPrimeIndex Q p / 2) : A) = 1
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : Aˣ => (u : A)) hpow
    have hQgcd : Q.gcd p = 1 := by
      simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
    rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
    · exact hplus
    · rw [hminus] at hscalar
      have htwo : (2 : ZMod p) = 0 := by
        norm_num only [Int.cast_neg, Int.cast_one] at hscalar
        linear_combination -hscalar
      have hu : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
        (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))
      exact False.elim (hu.ne_zero htwo)

/-- The negative character occurs exactly at the full local two-part. -/
theorem prime_Q_character_neg_one_iff_rank_twoPart_eq {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    jacobiSym Q p = -1 ↔
      (lucasRankMod 1 Q p hQ).factorization 2 = (lucasPrimeIndex Q p).factorization 2 := by
  have hLp : lucasPrimeIndex Q p ≠ 0 := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have hrank := (lucasRankMod_pos 1 Q p hp.ne_zero hQ).ne'
  have hle := ((Nat.factorization_le_iff_dvd hrank hLp).mpr
    (prime_lucasRank_dvd_primeIndex hp hp2 Q hQ hD)) 2
  have hiff := prime_Q_character_one_iff_rank_twoPart_lt hp hp2 Q hQ hD
  have hQgcd : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
  · have hlt := hiff.mp hplus
    simp only [hplus, show (1 : ℤ) ≠ -1 by decide, false_iff]
    omega
  · have hnlt : ¬ (lucasRankMod 1 Q p hQ).factorization 2 <
        (lucasPrimeIndex Q p).factorization 2 := by
      intro hh
      have hh' := hiff.mpr hh
      rw [hminus] at hh'
      norm_num at hh'
    simp only [hminus, true_iff]
    omega

private theorem twoPow_cast_next_zero (v : ℕ) :
    (2 : ZMod (2 ^ (v + 1))) ^ v * 2 = 0 := by
  rw [← pow_succ]
  have hh := (ZMod.natCast_eq_zero_iff (2 ^ (v + 1)) (2 ^ (v + 1))).mpr dvd_rfl
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh

private theorem twoPart_cast_eq_power {a v : ℕ} (ha : a ≠ 0)
    (hval : a.factorization 2 = v) :
    (a : ZMod (2 ^ (v + 1))) = (2 : ZMod (2 ^ (v + 1))) ^ v := by
  obtain ⟨t, d, hd, hshape⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hdn : d ≠ 0 := by intro hz; simp [hz] at hd
  have hd2 : ¬ 2 ∣ d := by
    intro hh
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hh)
  have ht : t = v := by
    rw [hshape, Nat.factorization_mul (by positivity) hdn, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hd2,
      add_zero] at hval
    exact hval
  subst t
  obtain ⟨b, hb⟩ := hd
  have hdb : d = 2 * b + 1 := by omega
  rw [hshape, hdb]
  push_cast
  linear_combination (b : ZMod (2 ^ (v + 1))) * twoPow_cast_next_zero v

private theorem twoPart_cast_zero_of_lt {a v : ℕ} (ha : a ≠ 0)
    (hval : v < a.factorization 2) : (a : ZMod (2 ^ (v + 1))) = 0 := by
  exact (ZMod.natCast_eq_zero_iff a _).mpr
    ((Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr (by omega))

private def terminalSign (v : ℕ) (χ : ℤ) : ZMod (2 ^ (v + 1)) :=
  if χ = -1 then 1 + (2 : ZMod (2 ^ (v + 1))) ^ v else 1

private theorem terminalSign_mul {v : ℕ} (hv : 0 < v) (χ ψ : ℤ)
    (hχ : χ = 1 ∨ χ = -1) (hψ : ψ = 1 ∨ ψ = -1) :
    terminalSign v (χ * ψ) = terminalSign v χ * terminalSign v ψ := by
  have hs : ((2 : ZMod (2 ^ (v + 1))) ^ v) ^ 2 = 0 := by
    rw [← pow_mul]
    have hh := (ZMod.natCast_eq_zero_iff (2 ^ (v * 2)) (2 ^ (v + 1))).mpr
      (pow_dvd_pow 2 (by omega : v + 1 ≤ v * 2))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hu : (1 + (2 : ZMod (2 ^ (v + 1))) ^ v) ^ 2 = 1 := by
    linear_combination hs + twoPow_cast_next_zero v
  rcases hχ with rfl | rfl <;> rcases hψ with rfl | rfl <;> norm_num [terminalSign]
  linear_combination -hu

/-- One local character, encoded in the square-zero layer modulo 2^(v+1).
The scalar delta is the actual discriminant character at p. -/
theorem prime_lucas_character_congruence {p v : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p)
    (hval : (lucasRankMod 1 Q p hQ).factorization 2 = v) :
    (p : ZMod (2 ^ (v + 1))) = (jacobiSym (1 - 4 * Q) p : ZMod (2 ^ (v + 1))) *
      terminalSign v (jacobiSym Q p) := by
  have hQgcd : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  have hLne : lucasPrimeIndex Q p ≠ 0 := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have hL : (lucasPrimeIndex Q p : ZMod (2 ^ (v + 1))) =
      if jacobiSym Q p = -1 then (2 : ZMod (2 ^ (v + 1))) ^ v else 0 := by
    rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
    · rw [hplus, if_neg (by decide : (1 : ℤ) ≠ -1)]
      apply twoPart_cast_zero_of_lt hLne
      rw [← hval]
      exact (prime_Q_character_one_iff_rank_twoPart_lt hp hp2 Q hQ hD).mp hplus
    · rw [hminus, if_pos rfl]
      apply twoPart_cast_eq_power hLne
      exact ((prime_Q_character_neg_one_iff_rank_twoPart_eq hp hp2 Q hQ hD).mp hminus).symm.trans hval
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hDplus | hDminus
  · rcases jacobiSym.eq_one_or_neg_one hQgcd with hQplus | hQminus
    · simp [terminalSign, lucasPrimeIndex, hDplus, hQplus, Nat.cast_sub hp.one_le] at hL ⊢
      linear_combination hL
    · simp [terminalSign, lucasPrimeIndex, hDplus, hQminus, Nat.cast_sub hp.one_le] at hL ⊢
      linear_combination hL
  · rcases jacobiSym.eq_one_or_neg_one hQgcd with hQplus | hQminus
    · simp [terminalSign, lucasPrimeIndex, hDminus, hQplus] at hL ⊢
      linear_combination hL
    · simp [terminalSign, lucasPrimeIndex, hDminus, hQminus] at hL ⊢
      linear_combination hL + twoPow_cast_next_zero v

private theorem twoPart_eq_of_cast_eq_power {a v : ℕ} (ha : a ≠ 0)
    (heq : (a : ZMod (2 ^ (v + 1))) = (2 : ZMod (2 ^ (v + 1))) ^ v) :
    a.factorization 2 = v := by
  have hmdiv : 2 ^ v ∣ a := by
    have hh := congrArg
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ v)) (ZMod (2 ^ v))) heq
    simp only [map_natCast, map_pow, map_ofNat] at hh
    have hz : (2 : ZMod (2 ^ v)) ^ v = 0 := by
      have hh' := (ZMod.natCast_eq_zero_iff (2 ^ v) (2 ^ v)).mpr dvd_rfl
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh'
    rw [hz] at hh
    exact (ZMod.natCast_eq_zero_iff a _).mp hh
  have hnext : ¬ 2 ^ (v + 1) ∣ a := by
    intro hh
    have ha0 := (ZMod.natCast_eq_zero_iff a (2 ^ (v + 1))).mpr hh
    have hz : (2 : ZMod (2 ^ (v + 1))) ^ v = 0 := heq.symm.trans ha0
    have hdiv : 2 ^ (v + 1) ∣ 2 ^ v := (ZMod.natCast_eq_zero_iff _ _).mp
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz)
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) v) hdiv
    have hlt : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self v)
    omega
  have hlow := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hmdiv
  have hnle : ¬ v + 1 ≤ a.factorization 2 := by
    intro hh
    exact hnext ((Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr hh)
  omega

/-- Multiplicative induction, without a squarefree or coprimality split,
retains the complete weighted character product. -/
private theorem character_congruence_of_prime_congruences {n v : ℕ}
    (hv : 0 < v) (Q D : ℤ) (hn : n ≠ 0)
    (hQ : Q.natAbs.Coprime n) (hD : D.natAbs.Coprime n)
    (hlocal : ∀ p : ℕ, Nat.Prime p → p ∣ n →
      (p : ZMod (2 ^ (v + 1))) = (jacobiSym D p : ZMod (2 ^ (v + 1))) *
        terminalSign v (jacobiSym Q p)) :
    (n : ZMod (2 ^ (v + 1))) = (jacobiSym D n : ZMod (2 ^ (v + 1))) *
      terminalSign v (jacobiSym Q n) := by
  revert hn hQ hD hlocal
  induction n using Nat.recOnMul with
  | zero => intro hn; exact False.elim (hn rfl)
  | one => intros; simp [terminalSign]
  | prime p hp =>
      intro _ _ _ hl
      exact hl p hp dvd_rfl
  | mul a b iha ihb =>
      intro hn hQ hD hl
      have ha : a ≠ 0 := left_ne_zero_of_mul hn
      have hb : b ≠ 0 := right_ne_zero_of_mul hn
      have had : a ∣ a * b := dvd_mul_right _ _
      have hbd : b ∣ a * b := dvd_mul_left _ _
      have hQa := hQ.of_dvd_right had
      have hQb := hQ.of_dvd_right hbd
      have hA := iha ha hQa (hD.of_dvd_right had)
        (fun p hp hd => hl p hp (hd.trans had))
      have hB := ihb hb hQb (hD.of_dvd_right hbd)
        (fun p hp hd => hl p hp (hd.trans hbd))
      have hJA : jacobiSym Q a = 1 ∨ jacobiSym Q a = -1 := by
        apply jacobiSym.eq_one_or_neg_one
        simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQa
      have hJB : jacobiSym Q b = 1 ∨ jacobiSym Q b = -1 := by
        apply jacobiSym.eq_one_or_neg_one
        simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQb
      rw [Nat.cast_mul, hA, hB, jacobiSym.mul_right' D ha hb,
        jacobiSym.mul_right' Q ha hb, Int.cast_mul,
        terminalSign_mul hv _ _ hJA hJB]
      ring

private theorem prime_Q_character_one_of_rank_twoPart_zero {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p)
    (hval : (lucasRankMod 1 Q p hQ).factorization 2 = 0) : jacobiSym Q p = 1 := by
  apply (prime_Q_character_one_iff_rank_twoPart_lt hp hp2 Q hQ hD).mpr
  rw [hval]
  have hLne : lucasPrimeIndex Q p ≠ 0 := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have h2L : 2 ∣ lucasPrimeIndex Q p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    unfold lucasPrimeIndex
    split <;> omega
  exact Nat.prime_two.factorization_pos_of_dvd hLne h2L

/-- The terminal character law already follows from synchronization of
the true prime-rank valuations. Strong Lucas supplies that synchronization;
ordinary acceptance is not silently substituted for it. -/
theorem lucas_terminal_character_of_common_rank {n v : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hval : ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v) :
    v ≤ (n + 1).factorization 2 ∧
      jacobiSym Q n = if v = (n + 1).factorization 2 then -1 else 1 := by
  have hNne : n + 1 ≠ 0 := by omega
  have hQgcd : Q.gcd n = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hpodd (p : ℕ) (hdiv : p ∣ n) : p ≠ 2 := ho.ne_two_of_dvd_nat hdiv
  by_cases hv0 : v = 0
  · subst v
    have hchi : jacobiSym Q n = 1 := by
      rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
      · exact hplus
      · obtain ⟨p, hp, hpn, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hminus
        have hh := prime_Q_character_one_of_rank_twoPart_zero hp (hpodd p hpn) Q
          (hQ.of_dvd_right hpn) (hD.of_dvd_right hpn) (hval p hp hpn)
        rw [hpJ] at hh
        norm_num at hh
    have hNtwo : 2 ∣ n + 1 := by
      have hh := Nat.odd_iff.mp ho
      omega
    have hNpos := Nat.prime_two.factorization_pos_of_dvd hNne hNtwo
    refine ⟨Nat.zero_le _, ?_⟩
    rw [if_neg (by omega), hchi]
  · have hv : 0 < v := Nat.pos_of_ne_zero hv0
    have hcongr := character_congruence_of_prime_congruences hv Q (1 - 4 * Q)
      (by omega) hQ hD (fun p hp hd => prime_lucas_character_congruence hp (hpodd p hd) Q
        (hQ.of_dvd_right hd) (hD.of_dvd_right hd) (hval p hp hd))
    rw [hJ] at hcongr
    rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
    · have hNzero : (n + 1 : ZMod (2 ^ (v + 1))) = 0 := by
        simp [terminalSign, hplus] at hcongr
        linear_combination hcongr
      have hd : 2 ^ (v + 1) ∣ n + 1 := (ZMod.natCast_eq_zero_iff _ _).mp
        (by simpa only [Nat.cast_add, Nat.cast_one] using hNzero)
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hNne).mp hd
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), hplus]
    · have hNpow : (n + 1 : ZMod (2 ^ (v + 1))) = (2 : ZMod (2 ^ (v + 1))) ^ v := by
        simp [terminalSign, hminus] at hcongr
        linear_combination hcongr - twoPow_cast_next_zero v
      have heq : (n + 1).factorization 2 = v := twoPart_eq_of_cast_eq_power hNne
        (by simpa only [Nat.cast_add, Nat.cast_one] using hNpow)
      refine ⟨by omega, ?_⟩
      rw [if_pos heq.symm, hminus]

theorem lucas_terminal_character_neg_one_iff {n v : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hval : ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v) :
    jacobiSym Q n = -1 ↔ v = (n + 1).factorization 2 := by
  rw [(lucas_terminal_character_of_common_rank hn ho Q hQ hD hJ hval).2]
  split_ifs <;> simp_all

/-- Strong Lucas provides one common genuine prime-rank valuation, with
the terminal sign determined by the full input n, including multiplicities. -/
theorem strongLucas_terminal_character {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    ∃ v : ℕ, (∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v) ∧
      v ≤ (n + 1).factorization 2 ∧
      jacobiSym Q n = if v = (n + 1).factorization 2 then -1 else 1 := by
  obtain ⟨v, hv⟩ := ((strongLucas_iff_ordinary_and_prime_twoAdic hn ho 1 Q hQ).mp
    (by simpa only [Int.cast_one] using hS)).2
  exact ⟨v, hv, lucas_terminal_character_of_common_rank hn ho Q hQ hD hJ hv⟩

/-- The scalar at the global half-index follows by reducing to every full
prime-power divisor. The rank stability used here retains all multiplicities. -/
theorem ordinaryLucas_ratio_half_character {n v : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hval : ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v)
    (hL : OrdinaryLucas n 1 (Q : ZMod n)) :
    (lucasRatio (1 : ZMod n) (Q : ZMod n) (intCast_isUnit_of_coprime Q n hQ) ^
        ((n + 1) / 2) : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1) =
      algebraMap (ZMod n) _ (jacobiSym Q n : ZMod n) := by
  have htwo : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
  have h2unit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr htwo
  have hNtwo : 2 ∣ n + 1 := by have hh := Nat.odd_iff.mp ho; omega
  have htwice : 2 * ((n + 1) / 2) = n + 1 := Nat.mul_div_cancel' hNtwo
  have hNpos : 0 < n + 1 := by omega
  have hdata (p E : ℕ) (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
      0 < lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) ∧
      lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) ∣ n + 1 ∧
      (lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv)).factorization 2 = v := by
    have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat hpn
    refine ⟨lucasRankMod_pos 1 Q _ (pow_ne_zero _ hp.ne_zero) _, ?_, ?_⟩
    · apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q (p ^ E)
        (htwo.of_dvd_right hdiv) (hQ.of_dvd_right hdiv) _).mp
      have hh := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hL
      simpa only [OrdinaryLucas, map_lucasU, map_one, map_intCast, map_zero,
        Int.cast_one] using hh
    · have hh := ordinaryLucas_rank_primePower_eq hp hp2 hE hdiv 1 Q
        (hQ.of_dvd_right hpn) (by simpa only [OrdinaryLucas, Int.cast_one] using hL)
      rw [show lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) =
        lucasRankMod 1 Q p (hQ.of_dvd_right hpn) from hh]
      exact hval p hp hpn
  have hchar := lucas_terminal_character_of_common_rank hn ho Q hQ hD hJ hval
  by_cases hterminal : v = (n + 1).factorization 2
  · have hchi : jacobiSym Q n = -1 := by simpa only [hterminal, if_pos] using hchar.2
    have hV : lucasV (1 : ZMod n) (Q : ZMod n) ((n + 1) / 2) = 0 := by
      have hiff := lucasV_mod_zero_iff_local_ratio 1 Q n hQ ((n + 1) / 2)
      simp only [Int.cast_one] at hiff
      apply hiff.mpr
      intro p E hp hE hdiv
      let A := QuadraticAlgebra (ZMod (p ^ E)) (-(Q : ZMod (p ^ E))) ((1 : ℤ) : ZMod (p ^ E))
      let g : Aˣ := lucasRatioMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv)
      have hrank : orderOf g = lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) := rfl
      have hd := hdata p E hp hE hdiv
      have hgN : g ^ (n + 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hrank]; exact hd.2.1)
      have hgnone : g ^ ((n + 1) / 2) ≠ 1 := by
        intro hh
        have hhdiv := orderOf_dvd_of_pow_eq_one hh
        rw [hrank] at hhdiv
        have hlt := (dvd_half_iff_twoPart_lt hd.1 hNpos hNtwo hd.2.1).mp hhdiv
        rw [hd.2.2, hterminal] at hlt
        omega
      have hsq : ((g ^ ((n + 1) / 2) : A)) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm _ 2, htwice]
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
          congrArg (fun u : Aˣ => (u : A)) hgN
      have hnorm : QuadraticAlgebra.norm (g ^ ((n + 1) / 2) : A) = 1 := by
        rw [map_pow]
        have hh := lucasRatio_norm ((1 : ℤ) : ZMod (p ^ E)) (Q : ZMod (p ^ E))
          (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv))
        change QuadraticAlgebra.norm (g : A) = 1 at hh
        rw [hh, one_pow]
      have hp2 := ho.ne_two_of_dvd_nat ((dvd_pow_self p hE.ne').trans hdiv)
      rcases primePower_norm_one_sq_eq_one hp hp2 hE _ hnorm hsq with hplus | hminus
      · exact False.elim (hgnone (Units.ext hplus))
      · exact Units.ext hminus
    have hh := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one (1 : ZMod n) (Q : ZMod n)
      (intCast_isUnit_of_coprime Q n hQ) _).mp hV
    have hh' := congrArg (fun u : (QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)ˣ =>
      (u : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)) hh
    simpa only [hchi, Int.cast_neg, Int.cast_one, map_neg, map_one,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hh'
  · have hchi : jacobiSym Q n = 1 := by simpa only [hterminal, if_false] using hchar.2
    have hU : lucasU (1 : ZMod n) (Q : ZMod n) ((n + 1) / 2) = 0 := by
      have hiff := lucasU_mod_zero_iff_local_ratio 1 Q n ho hQ ((n + 1) / 2)
      simp only [Int.cast_one] at hiff
      apply hiff.mpr
      intro p E hp hE hdiv
      have hd := hdata p E hp hE hdiv
      apply orderOf_dvd_iff_pow_eq_one.mp
      change lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) ∣ (n + 1) / 2
      apply (dvd_half_iff_twoPart_lt hd.1 hNpos hNtwo hd.2.1).mpr
      rw [hd.2.2]
      omega
    have hh := (lucasU_eq_zero_iff_ratio_pow_eq_one (1 : ZMod n) (Q : ZMod n)
      h2unit (intCast_isUnit_of_coprime Q n hQ) _).mp hU
    have hh' := congrArg (fun u : (QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)ˣ =>
      (u : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)) hh
    simpa only [hchi, Int.cast_one, map_one, Units.val_pow_eq_pow_val,
      Units.val_one] using hh'

/-- The Euler--Lucas half scalar. This is not Euler pseudoprimality to base Q. -/
theorem strongLucas_ratio_half_character {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    (lucasRatio (1 : ZMod n) (Q : ZMod n) (intCast_isUnit_of_coprime Q n hQ) ^
        ((n + 1) / 2) : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1) =
      algebraMap (ZMod n) _ (jacobiSym Q n : ZMod n) := by
  obtain ⟨hL, v, hv⟩ := (strongLucas_iff_ordinary_and_prime_twoAdic hn ho 1 Q hQ).mp
    (by simpa only [Int.cast_one] using hS)
  exact ordinaryLucas_ratio_half_character hn ho Q hQ hD hJ hv
    (by simpa only [Int.cast_one] using hL)

/-- The archived Euler--Frobenius scalar identity, retaining Q^((n+1)/2). -/
theorem strongLucas_omega_euler_scalar {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    (omega : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1) ^ (n + 1) =
      algebraMap (ZMod n) _ ((jacobiSym Q n : ZMod n) * (Q : ZMod n) ^ ((n + 1) / 2)) := by
  have hNtwo : 2 ∣ n + 1 := by have hh := Nat.odd_iff.mp ho; omega
  have hh := lucasRatio_pow_mul_scalar (1 : ZMod n) (Q : ZMod n)
    (intCast_isUnit_of_coprime Q n hQ) ((n + 1) / 2)
  rw [Nat.mul_div_cancel' hNtwo, strongLucas_ratio_half_character hn ho Q hQ hD hJ hS,
    ← map_mul] at hh
  exact hh.symm

theorem strongLucas_lucasV_euler_scalar {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    lucasV (1 : ZMod n) (Q : ZMod n) (n + 1) =
      2 * (jacobiSym Q n : ZMod n) * (Q : ZMod n) ^ ((n + 1) / 2) := by
  rw [lucasV_eq_trace_omega_pow, strongLucas_omega_euler_scalar hn ho Q hQ hD hJ hS]
  simp only [algebraMap_eq, mul_zero, add_zero]
  ring

#print axioms dvd_half_iff_twoPart_lt
#print axioms prime_Q_character_one_iff_rank_twoPart_lt
#print axioms prime_Q_character_neg_one_iff_rank_twoPart_eq
#print axioms prime_lucas_character_congruence
#print axioms lucas_terminal_character_of_common_rank
#print axioms lucas_terminal_character_neg_one_iff
#print axioms strongLucas_terminal_character
#print axioms ordinaryLucas_ratio_half_character
#print axioms strongLucas_ratio_half_character
#print axioms strongLucas_omega_euler_scalar
#print axioms strongLucas_lucasV_euler_scalar

end BPSW
