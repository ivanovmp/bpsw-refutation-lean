import BPSW.StrongNeutralStarter

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.SharedNeighbourStarter

private theorem negative_power_at_odd_index {R : Type*} [Monoid R] [HasDistribNeg R]
    (g : R) {m c d : ℕ} (hd : Odd d) (hNe : (-1 : R) ≠ 1)
    (hKnown : g ^ (m * c) = -1) (hSquare : (g ^ (m * d)) ^ 2 = 1) :
    g ^ (m * d) = -1 := by
  have hFirstNe : g ^ (m * d) ≠ 1 := by
    intro hOne
    have h := congrArg (fun x : R => x ^ c) hOne
    rw [← pow_mul, show m * d * c = m * c * d by ring, pow_mul,
      hKnown, hd.neg_one_pow, one_pow] at h
    exact hNe h
  have hKnownSquare : (g ^ (m * c)) ^ 2 = 1 := by
    rw [hKnown, pow_two, neg_mul_neg, one_mul]
  exact (pow_involution_unique g (m * d) (m * c) hSquare hFirstNe
    hKnownSquare (fun h => hNe (hKnown.symm.trans h))).trans hKnown

private theorem prime_two_half_power {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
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

private theorem prime_ratio_half_power {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hpChar : jacobiSym 5 p = -1) (hQp : (-1 : ℤ).natAbs.Coprime p) :
    lucasRatio (1 : ZMod p) ((-1 : ℤ) : ZMod p)
        (intCast_isUnit_of_coprime (-1) p hQp) ^ ((p + 1) / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hJ : jacobiSym (1 - 4 * (-1)) p = -1 := by simpa using hpChar
  have hChar : jacobiSym (-1) p = -1 := by
    rw [jacobiSym.at_neg_one (hp.odd_of_ne_two hp2), ZMod.χ₄_nat_three_mod_four (by omega)]
  apply Units.ext
  simpa only [hChar, Int.cast_neg, Int.cast_one, map_neg, map_one,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
    prime_lucasRatio_half_inert hp hp2 (-1) hQp hJ

/-- On an inert prime congruent to three modulo eight, weak vanishing at
the neighbouring indices of an input congruent to three modulo eight
forces the two synchronized strong stages. -/
theorem prime_strong_stages_of_local_weak {p N : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3) (hpChar : jacobiSym 5 p = -1) (hN8 : N % 8 = 3)
    (hF : (2 : ZMod p) ^ (N - 1) = 1)
    (hL : lucasU (1 : ZMod p) (-1) (N + 1) = 0) :
    (2 : ZMod p) ^ ((N - 1) / 2) = -1 ∧ lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
  letI : Fact (2 < p) := ⟨by omega⟩
  have hd : Odd ((N - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have he : Odd ((N + 1) / 4) := Nat.odd_iff.mpr (by omega)
  have hNd : (N - 1) / 2 * 2 = N - 1 := by omega
  have hNe : (N + 1) / 2 * 2 = N + 1 := by omega
  constructor
  · have hKnown : (2 : ZMod p) ^ (1 * ((p - 1) / 2)) = -1 := by
      simpa only [one_mul] using prime_two_half_power hp hp8
    have hSqu : ((2 : ZMod p) ^ (1 * ((N - 1) / 2))) ^ 2 = 1 := by
      rw [one_mul, ← pow_mul, hNd]
      exact hF
    simpa only [one_mul] using
      negative_power_at_odd_index (2 : ZMod p) hd ZMod.neg_one_ne_one hKnown hSqu
  · let Q : ℤ := -1
    have hQp : Q.natAbs.Coprime p := by simp [Q]
    let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
    have hu := intCast_isUnit_of_coprime Q p hQp
    let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) hu
    have hTwo : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))
    have hNeg : (-1 : Aˣ) ≠ 1 := by
      intro h
      have hre := congrArg (fun x : Aˣ => (x : A).re) h
      change (-1 : ZMod p) = 1 at hre
      exact ZMod.neg_one_ne_one hre
    have hKnown : g ^ (2 * ((p + 1) / 4)) = -1 := by
      rw [show 2 * ((p + 1) / 4) = (p + 1) / 2 by omega]
      exact prime_ratio_half_power hp hp8 hpChar hQp
    have hPow : g ^ (N + 1) = 1 :=
      (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hu _).mp
        (by simpa only [Q, Int.cast_neg, Int.cast_one] using hL)
    have hIdx : 2 * ((N + 1) / 4) = (N + 1) / 2 := by omega
    have hSqu : (g ^ (2 * ((N + 1) / 4))) ^ 2 = 1 := by rw [hIdx, ← pow_mul, hNe, hPow]
    have hResult := negative_power_at_odd_index g he hNeg hKnown hSqu
    rw [hIdx] at hResult
    have hh := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hu _).mpr hResult
    simpa only [Q, Int.cast_neg, Int.cast_one] using hh

/-- For an inert prime a and a positive cofactor P, the two weak
congruences of aP modulo a reduce to the common index P minus one. -/
theorem local_weak_at_prime_iff_cofactor_index {a P : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1) (hP : 0 < P) :
    ((2 : ZMod a) ^ (a * P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (a * P + 1) = 0) ↔
      ((2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0) := by
  have ha2 := haOdd.ne_two_of_dvd_nat (dvd_refl a)
  have hScalar : (2 : ZMod a) ^ (a * P - 1) = (2 : ZMod a) ^ (P - 1) := by
    have hSplit : a * P = (a - 1) * P + P := calc
      a * P = (a - 1 + 1) * P := by rw [Nat.sub_add_cancel ha.one_le]
      _ = _ := by ring
    have hExp : a * P - 1 = (a - 1) * P + (P - 1) := by omega
    have hF : (2 : ZMod a) ^ (a - 1) = 1 := prime_implies_fermat2 ha ha2
    rw [hExp, pow_add, pow_mul _ (a - 1), hF, one_pow, one_mul]
  have hTwo : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr haOdd)
  have hUnit : IsUnit (-1 : ZMod a) := isUnit_one.neg
  let g := lucasRatio (1 : ZMod a) (-1) hUnit
  have hChar : jacobiSym (1 - 4 * (-1)) a = -1 := by simpa using haChar
  have hOrd : lucasU (1 : ZMod a) (-1) (a + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_neg, Int.cast_one] using
      prime_ordinaryLucas_of_jacobi ha ha2 (-1) hChar
  have hPow : g ^ (a + 1) = 1 :=
    (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mp hOrd
  have hSplit : (a + 1) * P = a * P + P := by ring
  have hExp : (a * P + 1) + (P - 1) = (a + 1) * P := by omega
  have hBoth : g ^ (a * P + 1) * g ^ (P - 1) = 1 := by
    rw [← pow_add, hExp, pow_mul, hPow, one_pow]
  rw [hScalar, lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit,
    lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit]
  change ((2 : ZMod a) ^ (P - 1) = 1 ∧ g ^ (a * P + 1) = 1) ↔
    ((2 : ZMod a) ^ (P - 1) = 1 ∧ g ^ (P - 1) = 1)
  exact and_congr_right (fun _ => ⟨fun hh => by rwa [hh, one_mul] at hBoth,
    fun hh => by rwa [hh, mul_one] at hBoth⟩)

/-- When the cofactor supplies its own neighbouring divisibilities, both
original Booleans are equivalent to the two weak congruences at the
additional prime. -/
theorem shared_neighbour_starter_iff_at_prime {a : ℕ} {J : Finset ℕ}
    (ha : a.Prime) (ha5 : 5 < a) (ha8 : a % 8 = 3) (haChar : jacobiSym 5 a = -1)
    (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ 5 < p ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hResidue : (∏ p ∈ J, p) ≡ 1 [MOD 40])
    (hNeighbours : ∀ p ∈ J, p - 1 ∣ a * (∏ q ∈ J, q) - 1 ∧
      p + 1 ∣ a * (∏ q ∈ J, q) + 1) :
    let N := a * ∏ p ∈ J, p
    InputGuards N 0 ∧ ¬ N.Prime ∧ (bpswSS N = true ↔ bpswWW N = true) ∧
      (bpswWW N = true ↔ (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0) := by
  let P := ∏ p ∈ J, p
  let N := a * P
  change InputGuards N 0 ∧ ¬ N.Prime ∧ (bpswSS N = true ↔ bpswWW N = true) ∧
    (bpswWW N = true ↔ (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0)
  have hP : 0 < P := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNPos : 0 < N := Nat.mul_pos ha.pos hP
  have haN : a ∣ N := dvd_mul_right a P
  have hN3 : 3 ≤ N := (by omega : 3 ≤ a).trans (Nat.le_of_dvd hNPos haN)
  have hMod40 : N ≡ a [MOD 40] := by simpa only [N, P, mul_one] using hResidue.mul_left a
  have hN8 : N % 8 = 3 :=
    (show N % 8 = a % 8 from hMod40.of_dvd (by decide : 8 ∣ 40)).trans ha8
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  have hZeroD : selfridgeD 0 = 5 := by decide
  have hZeroQ : selfridgeQ 0 = -1 := by decide
  have hSame := WeakNeutralStarter.selfridge_character_of_congruence 0 hNOdd
    (Nat.odd_iff.mpr (by omega : a % 2 = 1)) (hMod40.of_dvd (by decide))
    (hMod40.of_dvd (by decide))
  have hNChar : jacobiSym 5 N = -1 := by
    rw [hZeroD] at hSame
    exact hSame.trans haChar
  have hGuard := d5_inputGuards_of_jacobi_neg_one hN3 hNOdd hNChar
  have hFac : N = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  have hPrimeAll (p : ℕ) (hp : p ∈ insert a J) : p.Prime ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1 := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ⟨ha, ha8, haChar⟩
    · exact ⟨(hPrime p hpJ).1, (hPrime p hpJ).2.2.1, (hPrime p hpJ).2.2.2⟩
  have hComposite : ¬ N.Prime := by
    rw [hFac]
    apply distinct_prime_product_not_prime _ (fun p hp => (hPrimeAll p hp).1)
    rw [Finset.card_insert_of_notMem haJ]
    have := Finset.card_pos.mpr hJ
    omega
  have hWWLocal (hWW : bpswWW N = true) :
      (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0 := by
    rcases (bpswWW_spec N).mp hWW with hTwo | ⟨l, hGuard', hF, hL⟩
    · omega
    · have hSel : l = 0 := selected_unique hGuard'.2.2.2.1 hGuard.2.2.2.1
      subst l
      have hF' := congrArg (ZMod.castHom haN (ZMod a)) hF
      have hL' : lucasU (1 : ZMod N) (-1) (N + 1) = 0 := by
        simpa only [OrdinaryLucas, hZeroQ, Int.cast_neg, Int.cast_one] using hL
      have hL'' := congrArg (ZMod.castHom haN (ZMod a)) hL'
      exact ⟨by simpa only [map_pow, map_ofNat, map_one] using hF',
        by simpa only [map_lucasU, map_one, map_neg, map_zero] using hL''⟩
  have hLocalSS
      (hLocal : (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0) :
      bpswSS N = true := by
    have hStages (p : ℕ) (hp : p ∈ insert a J) :
        (2 : ZMod p) ^ ((N - 1) / 2) = -1 ∧ lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
      obtain ⟨hpPrime, hp8, hpChar⟩ := hPrimeAll p hp
      apply prime_strong_stages_of_local_weak hpPrime hp8 hpChar hN8
      · rcases Finset.mem_insert.mp hp with hpA | hpJ
        · subst p
          exact hLocal.1
        · obtain ⟨r, hr⟩ := (hNeighbours p hpJ).1
          have hp2 : p ≠ 2 := by omega
          have hF : (2 : ZMod p) ^ (p - 1) = 1 := prime_implies_fermat2 hpPrime hp2
          rw [hr, pow_mul, hF, one_pow]
      · rcases Finset.mem_insert.mp hp with hpA | hpJ
        · subst p
          exact hLocal.2
        · have hp2 : p ≠ 2 := by omega
          have hJ' : jacobiSym (1 - 4 * (-1)) p = -1 := by simpa using hpChar
          have hU : lucasU (1 : ZMod p) (-1) (p + 1) = 0 := by
            simpa only [OrdinaryLucas, Int.cast_neg, Int.cast_one] using
              prime_ordinaryLucas_of_jacobi hpPrime hp2 (-1) hJ'
          have hTwo : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
            (Nat.coprime_two_left.mpr (hpPrime.odd_of_ne_two hp2))
          have hUnit : IsUnit (-1 : ZMod p) := isUnit_one.neg
          have hRank := (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mp hU
          exact (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mpr
            (hRank.trans (hNeighbours p hpJ).2)
    obtain ⟨hMR, hLucas⟩ := StrongNeutralStarter.strong_components_of_common_local_stages
      (i := 1) (j := 2) (Q := -1) (fun _ => (N - 1) / 2) (fun _ => (N + 1) / 4)
      hFac (by omega) (Finset.insert_nonempty _ _)
      (fun p hp => ⟨(hPrimeAll p hp).1, Nat.odd_iff.mpr (by have := (hPrimeAll p hp).2.1; omega),
        by simp⟩)
      (fun _ _ => ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega),
        by norm_num only [pow_one]; rw [show 2 * ((N - 1) / 2) = N - 1 by omega],
        by norm_num only [show (2 : ℕ) ^ 2 = 4 by decide];
           rw [show 4 * ((N + 1) / 4) = N + 1 by omega]⟩)
      (fun p hp => by simpa only [show (1 : ℕ) ≠ 0 by decide, if_false,
        Nat.sub_self, pow_zero, one_mul] using (hStages p hp).1)
      (fun p hp => by simpa only [show (2 : ℕ) ≠ 0 by decide, if_false,
        show (2 : ℕ) - 1 = 1 by decide, pow_one, Int.cast_neg, Int.cast_one,
        show 2 * ((N + 1) / 4) = (N + 1) / 2 by omega] using (hStages p hp).2)
    exact (bpswSS_spec N).mpr (Or.inr ⟨0, hGuard, hMR, by simpa only [hZeroQ] using hLucas⟩)
  have hSSWW (hSS : bpswSS N = true) : bpswWW N = true :=
    (bpswWW_spec N).mpr (acceptsSS_implies_WW ((bpswSS_spec N).mp hSS))
  exact ⟨hGuard, hComposite, ⟨hSSWW, fun h => hLocalSS (hWWLocal h)⟩,
    ⟨hWWLocal, fun h => hSSWW (hLocalSS h)⟩⟩

/-- The selected composite has both original Boolean outcomes determined
by exponentiation and the Lucas term at the cofactor minus one modulo a. -/
theorem shared_neighbour_starter_iff_cofactor_index {a : ℕ} {J : Finset ℕ}
    (ha : a.Prime) (ha5 : 5 < a) (ha8 : a % 8 = 3) (haChar : jacobiSym 5 a = -1)
    (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ 5 < p ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hResidue : (∏ p ∈ J, p) ≡ 1 [MOD 40])
    (hNeighbours : ∀ p ∈ J, p - 1 ∣ a * (∏ q ∈ J, q) - 1 ∧
      p + 1 ∣ a * (∏ q ∈ J, q) + 1) :
    let P := ∏ p ∈ J, p
    let N := a * P
    InputGuards N 0 ∧ ¬ N.Prime ∧ (bpswSS N = true ↔ bpswWW N = true) ∧
      (bpswWW N = true ↔ (2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0) := by
  obtain ⟨hGuard, hComposite, hSSWW, hLocal⟩ := shared_neighbour_starter_iff_at_prime
    ha ha5 ha8 haChar haJ hJ hPrime hResidue hNeighbours
  exact ⟨hGuard, hComposite, hSSWW, hLocal.trans (local_weak_at_prime_iff_cofactor_index
    ha (Nat.odd_iff.mpr (by omega)) haChar (Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)))⟩

end BPSW.SharedNeighbourStarter

#check @BPSW.SharedNeighbourStarter.prime_strong_stages_of_local_weak
#check @BPSW.SharedNeighbourStarter.local_weak_at_prime_iff_cofactor_index
#check @BPSW.SharedNeighbourStarter.shared_neighbour_starter_iff_at_prime
#check @BPSW.SharedNeighbourStarter.shared_neighbour_starter_iff_cofactor_index
#print axioms BPSW.SharedNeighbourStarter.prime_strong_stages_of_local_weak
#print axioms BPSW.SharedNeighbourStarter.local_weak_at_prime_iff_cofactor_index
#print axioms BPSW.SharedNeighbourStarter.shared_neighbour_starter_iff_at_prime
#print axioms BPSW.SharedNeighbourStarter.shared_neighbour_starter_iff_cofactor_index
