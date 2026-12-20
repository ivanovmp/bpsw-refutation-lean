import BPSW.WeakNeutralStarter

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.StrongNeutralStarter

private theorem odd_parts_of_dvd {i s c d : ℕ} (hc : Odd c) (hd : Odd d)
    (hDiv : 2 ^ i * c ∣ 2 ^ s * d) : i ≤ s ∧ ∃ q : ℕ, Odd q ∧ d = c * q := by
  constructor
  · by_contra! h
    have hTwo : 2 ^ (s + 1) ∣ 2 ^ s * d :=
      (pow_dvd_pow 2 (show s + 1 ≤ i by omega)).trans ((dvd_mul_right _ _).trans hDiv)
    rw [pow_succ] at hTwo
    have hdTwo := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ s) hTwo
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hdTwo)
  · have hcDiv : c ∣ 2 ^ s * d := (dvd_mul_left _ _).trans hDiv
    obtain ⟨q, hq⟩ := (hc.coprime_two_right.pow_right s).dvd_of_dvd_mul_left hcDiv
    exact ⟨q, (Nat.odd_mul.mp (hq ▸ hd)).2, hq⟩

private theorem two_pow_mul_eq_double {i d : ℕ} (hi : 0 < i) :
    2 ^ i * d = (2 ^ (i - 1) * d) * 2 := by
  rw [Nat.mul_right_comm (2 ^ (i - 1)) d 2, ← pow_succ, Nat.sub_add_cancel hi]

private theorem local_annihilators_of_stages {p i j d e : ℕ} {Q : ℤ}
    (hpOdd : Odd p) (hQp : Nat.Coprime Q.natAbs p)
    (hMR : if i = 0 then (2 : ZMod p) ^ d = 1 else (2 : ZMod p) ^ (2 ^ (i - 1) * d) = -1)
    (hLucas : if j = 0 then lucasU (1 : ZMod p) (Q : ZMod p) e = 0
      else lucasV (1 : ZMod p) (Q : ZMod p) (2 ^ (j - 1) * e) = 0) :
    (2 : ZMod p) ^ (2 ^ i * d) = 1 ∧ lucasU (1 : ZMod p) (Q : ZMod p) (2 ^ j * e) = 0 := by
  constructor
  · by_cases hi : i = 0
    · simpa only [hi, if_pos, pow_zero, one_mul] using hMR
    · rw [if_neg hi] at hMR
      rw [two_pow_mul_eq_double (Nat.pos_of_ne_zero hi), pow_mul, hMR]
      ring
  · by_cases hj : j = 0
    · simpa only [hj, if_pos, pow_zero, one_mul] using hLucas
    · rw [if_neg hj] at hLucas
      have hTwo : IsUnit (2 : ZMod p) :=
        (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hpOdd)
      have hUnit := intCast_isUnit_of_coprime Q p hQp
      have hPow := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hUnit _).mp hLucas
      apply (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mpr
      rw [two_pow_mul_eq_double (Nat.pos_of_ne_zero hj), pow_mul, hPow,
        pow_two, neg_mul_neg, one_mul]

/-- At a product of distinct primes, common strong stages of any local
annihilating indices dividing the corresponding neighbouring index give
the two original strong components. -/
theorem strong_components_of_common_local_stages
    {N i j : ℕ} {Q : ℤ} {S : Finset ℕ} (D E : ℕ → ℕ)
    (hN : N = ∏ p ∈ S, p) (hNOne : 1 < N) (hS : S.Nonempty)
    (hPrime : ∀ p ∈ S, p.Prime ∧ Odd p ∧ Nat.Coprime Q.natAbs p)
    (hPeriods : ∀ p ∈ S, Odd (D p) ∧ Odd (E p) ∧
      2 ^ i * D p ∣ N - 1 ∧ 2 ^ j * E p ∣ N + 1)
    (hMR : ∀ p ∈ S, if i = 0 then (2 : ZMod p) ^ D p = 1
      else (2 : ZMod p) ^ (2 ^ (i - 1) * D p) = -1)
    (hLucas : ∀ p ∈ S, if j = 0 then lucasU (1 : ZMod p) (Q : ZMod p) (E p) = 0
      else lucasV (1 : ZMod p) (Q : ZMod p) (2 ^ (j - 1) * E p) = 0) :
    StrongMR2 N ∧ StrongLucas N 1 (Q : ZMod N) := by
  obtain ⟨s, d, hd, hMinus⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N - 1 ≠ 0)
  obtain ⟨t, e, he, hPlus⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N + 1 ≠ 0)
  have hDFactor (p : ℕ) (hp : p ∈ S) : i ≤ s ∧ ∃ q : ℕ, Odd q ∧ d = D p * q := by
    obtain ⟨hD, _, hDiv, _⟩ := hPeriods p hp
    rw [hMinus] at hDiv
    exact odd_parts_of_dvd hD hd hDiv
  have hEFactor (p : ℕ) (hp : p ∈ S) : j ≤ t ∧ ∃ q : ℕ, Odd q ∧ e = E p * q := by
    obtain ⟨_, hE, _, hDiv⟩ := hPeriods p hp
    rw [hPlus] at hDiv
    exact odd_parts_of_dvd hE he hDiv
  obtain ⟨p₀, hp₀⟩ := hS
  have hiS := (hDFactor p₀ hp₀).1
  have hjT := (hEFactor p₀ hp₀).1
  have hCast (w : ℤ) (hw : ∀ p ∈ S, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
    hN.symm ▸ intCast_zero_of_distinct_primes S w (fun p hp => (hPrime p hp).1) hw
  refine ⟨⟨s, d, hMinus, hd, ?_⟩, ⟨t, e, hPlus, he, ?_⟩⟩
  · by_cases hi : i = 0
    · left
      apply sub_eq_zero.mp
      have hZero : (((2 : ℤ) ^ d - 1 : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, _, hq⟩ := (hDFactor p hp).2
        have hLocal := hMR p hp
        rw [if_pos hi] at hLocal
        push_cast
        rw [hq, pow_mul, hLocal, one_pow, sub_self]
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero
    · refine Or.inr ⟨i - 1, by omega, ?_⟩
      apply eq_neg_iff_add_eq_zero.mpr
      have hZero : (((2 : ℤ) ^ (2 ^ (i - 1) * d) + 1 : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, hqOdd, hq⟩ := (hDFactor p hp).2
        have hLocal := hMR p hp
        rw [if_neg hi] at hLocal
        push_cast
        rw [hq, ← Nat.mul_assoc, pow_mul, hLocal, hqOdd.neg_one_pow, neg_add_cancel]
      simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero
  · by_cases hj : j = 0
    · left
      have hZero : ((lucasU (1 : ℤ) Q e : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, _, hq⟩ := (hEFactor p hp).2
        have hTwo : IsUnit (2 : ZMod p) :=
          (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr (hPrime p hp).2.1)
        have hUnit := intCast_isUnit_of_coprime Q p (hPrime p hp).2.2
        have hLocal := hLucas p hp
        rw [if_pos hj] at hLocal
        have hPow := (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mp hLocal
        rw [intCast_lucasU, Int.cast_one]
        apply (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mpr
        rw [hq, pow_mul, hPow, one_pow]
      simpa only [intCast_lucasU, Int.cast_one] using hZero
    · refine Or.inr ⟨j - 1, by omega, ?_⟩
      have hZero : ((lucasV (1 : ℤ) Q (2 ^ (j - 1) * e) : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, hqOdd, hq⟩ := (hEFactor p hp).2
        have hUnit := intCast_isUnit_of_coprime Q p (hPrime p hp).2.2
        have hLocal := hLucas p hp
        rw [if_neg hj] at hLocal
        have hPow := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hUnit _).mp hLocal
        rw [intCast_lucasV, Int.cast_one]
        apply (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hUnit _).mpr
        rw [hq, ← Nat.mul_assoc, pow_mul, hPow, hqOdd.neg_one_pow]
      simpa only [intCast_lucasV, Int.cast_one] using hZero

/-- At a neutral starter product the common local stages suffice for the
original SS Boolean at the starter's actual selector. Their indices are
allowed to be proper divisors of the starter's neighbours. -/
theorem strong_neutral_starter {a k M i j : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (haOdd : Odd a) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrefix : ∀ l < k, jacobiSym (selfridgeD l) a = 1)
    (hFinal : jacobiSym (selfridgeD k) a = -1)
    (haQ : Nat.Coprime (selfridgeQ k).natAbs a)
    (hMinus : a - 1 ∣ M) (hPlus : a + 1 ∣ M) (hFour : 4 ∣ M)
    (hDisc : ∀ l ≤ k, (selfridgeD l).natAbs ∣ M)
    (hPrime : ∀ p ∈ J, p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p)
    (D E : ℕ → ℕ)
    (hPeriods : ∀ p ∈ insert a J, Odd (D p) ∧ Odd (E p) ∧
      2 ^ i * D p ∣ a - 1 ∧ 2 ^ j * E p ∣ a + 1)
    (hMR : ∀ p ∈ insert a J, if i = 0 then (2 : ZMod p) ^ D p = 1
      else (2 : ZMod p) ^ (2 ^ (i - 1) * D p) = -1)
    (hLucas : ∀ p ∈ insert a J, if j = 0 then lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (E p) = 0
      else lucasV (1 : ZMod p) (selfridgeQ k : ZMod p) (2 ^ (j - 1) * E p) = 0)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD M]) :
    let N := a * ∏ p ∈ J, p
    InputGuards N k ∧ bpswSS N = true ∧ ¬ N.Prime := by
  let N := a * ∏ p ∈ J, p
  change InputGuards N k ∧ bpswSS N = true ∧ ¬ N.Prime
  have hWeakPeriods (p : ℕ) (hp : p ∈ J) :
      2 ^ i * D p ∣ a - 1 ∧ 2 ^ j * E p ∣ a + 1 ∧ 0 < 2 ^ j * E p ∧
        (2 : ZMod p) ^ (2 ^ i * D p) = 1 ∧
          lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (2 ^ j * E p) = 0 := by
    have hp' : p ∈ insert a J := Finset.mem_insert_of_mem hp
    obtain ⟨_, hEOdd, hD, hE⟩ := hPeriods p hp'
    have hEPos : 0 < E p := hEOdd.pos
    exact ⟨hD, hE, by positivity, local_annihilators_of_stages (hPrime p hp).2.1
      (hPrime p hp).2.2 (hMR p hp') (hLucas p hp')⟩
  obtain ⟨hGuard, _, hComposite⟩ := WeakNeutralStarter.weak_neutral_starter
    ha haOdd haJ hJ hPrefix hFinal haQ hMinus hPlus hFour hDisc hPrime
    (fun p => 2 ^ i * D p) (fun p => 2 ^ j * E p) hWeakPeriods hNeutral
  have hNOne : 1 < N := by have := hGuard.1; omega
  have hNPos : 0 < N := by omega
  have hCong (m : ℕ) (hm : m ∣ M) : N ≡ a [MOD m] := by
    simpa only [N, mul_one] using (hNeutral.of_dvd hm).mul_left a
  have hMinusDiv : a - 1 ∣ N - 1 := by
    have hh := (hCong (a - 1) hMinus).sub hNPos ha.pos (Nat.ModEq.refl 1)
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hPlusDiv : a + 1 ∣ N + 1 := by
    have hh := (hCong (a + 1) hPlus).add_right 1
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hFac : N = ∏ p ∈ insert a J, p := by simp only [N, Finset.prod_insert haJ]
  have hFacPrime (p : ℕ) (hp : p ∈ insert a J) :
      p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ⟨ha, haOdd, haQ⟩
    · exact hPrime p hpJ
  have hFacPeriods (p : ℕ) (hp : p ∈ insert a J) : Odd (D p) ∧ Odd (E p) ∧
      2 ^ i * D p ∣ N - 1 ∧ 2 ^ j * E p ∣ N + 1 := by
    obtain ⟨hDOdd, hEOdd, hD, hE⟩ := hPeriods p hp
    exact ⟨hDOdd, hEOdd, hD.trans hMinusDiv, hE.trans hPlusDiv⟩
  obtain ⟨hStrongMR, hStrongLucas⟩ := strong_components_of_common_local_stages D E hFac hNOne
    (Finset.insert_nonempty _ _) hFacPrime hFacPeriods hMR hLucas
  exact ⟨hGuard, (bpswSS_spec N).mpr (Or.inr ⟨k, hGuard, hStrongMR, hStrongLucas⟩), hComposite⟩

end BPSW.StrongNeutralStarter

#check @BPSW.StrongNeutralStarter.strong_components_of_common_local_stages
#check @BPSW.StrongNeutralStarter.strong_neutral_starter
#print axioms BPSW.StrongNeutralStarter.strong_components_of_common_local_stages
#print axioms BPSW.StrongNeutralStarter.strong_neutral_starter
