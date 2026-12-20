import BPSW.SharedWeakCofactor

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.SharedInertStages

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

/-- At an inert prime sharing the successor depth of the input, ordinary
Lucas vanishing forces the initial U stage at depth one and the final V
stage at larger depth. -/
theorem prime_inert_local_stage {p N s e ep : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hpChar : jacobiSym 5 p = -1)
    (hN : N + 1 = 2 ^ (s + 1) * e) (he : Odd e)
    (hP : p + 1 = 2 ^ (s + 1) * ep) (hep : Odd ep)
    (hL : lucasU (1 : ZMod p) (-1) (N + 1) = 0) :
    if s = 0 then lucasU (1 : ZMod p) (-1) e = 0
    else lucasV (1 : ZMod p) (-1) (2 ^ s * e) = 0 := by
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  let Q : ℤ := -1
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  have hTwo : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hpOdd)
  have hQp : Q.natAbs.Coprime p := by simp [Q]
  have hu := intCast_isUnit_of_coprime Q p hQp
  let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) hu
  have hChar : jacobiSym (1 - 4 * Q) p = -1 := by simpa [Q] using hpChar
  have hPHalf : (p + 1) / 2 = 2 ^ s * ep := by
    have h : p + 1 = (2 ^ s * ep) * 2 := by rw [hP, pow_succ]; ring
    omega
  have hHalf : (g ^ (2 ^ s * ep) : A) = algebraMap (ZMod p) A (jacobiSym Q p : ZMod p) := by
    rw [← hPHalf]
    exact prime_lucasRatio_half_inert hp hp2 Q hQp hChar
  have hPow : g ^ (N + 1) = 1 :=
    (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hu _).mp
      (by simpa only [Q, Int.cast_neg, Int.cast_one] using hL)
  by_cases hs : s = 0
  · subst s
    have hp4 : p % 4 = 1 := by
      have hh := Nat.odd_iff.mp hep
      norm_num only [Nat.zero_add, pow_one] at hP
      omega
    have hSign : jacobiSym Q p = 1 := by
      change jacobiSym (-1) p = 1
      rw [jacobiSym.at_neg_one hpOdd, ZMod.χ₄_nat_one_mod_four hp4]
    have hPeriod : g ^ ep = 1 := by
      apply Units.ext
      simpa only [hSign, pow_zero, one_mul, Int.cast_one, map_one,
        Units.val_pow_eq_pow_val, Units.val_one] using hHalf
    have hOddOrder : (orderOf g).Coprime 2 :=
      hep.coprime_two_right.of_dvd_left (orderOf_dvd_of_pow_eq_one hPeriod)
    have hFull : orderOf g ∣ 2 * e := by
      have hh := orderOf_dvd_of_pow_eq_one hPow
      simpa only [hN, Nat.zero_add, pow_one] using hh
    have hePow : g ^ e = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hOddOrder.dvd_of_dvd_mul_left hFull)
    rw [if_pos rfl]
    have hU := (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hu _).mpr hePow
    simpa only [Q, Int.cast_neg, Int.cast_one] using hU
  · have hFour : 4 ∣ p + 1 := by
      rw [hP]
      exact (pow_dvd_pow 2 (show 2 ≤ s + 1 by omega)).trans (dvd_mul_right _ _)
    have hp4 : p % 4 = 3 := by
      have hh := Nat.dvd_iff_mod_eq_zero.mp hFour
      omega
    have hSign : jacobiSym Q p = -1 := by
      change jacobiSym (-1) p = -1
      rw [jacobiSym.at_neg_one hpOdd, ZMod.χ₄_nat_three_mod_four hp4]
    have hKnown : g ^ (2 ^ s * ep) = -1 := by
      apply Units.ext
      simpa only [hSign, Int.cast_neg, Int.cast_one, map_neg, map_one,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hHalf
    have hNe : (-1 : Aˣ) ≠ 1 := by
      intro h
      have hre := congrArg (fun x : Aˣ => (x : A).re) h
      change (-1 : ZMod p) = 1 at hre
      exact ZMod.neg_one_ne_one hre
    have hSquare : (g ^ (2 ^ s * e)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 ^ s * e * 2 = 2 ^ (s + 1) * e by rw [pow_succ]; ring, ← hN]
      exact hPow
    have hResult := negative_power_at_odd_index g he hNe hKnown hSquare
    rw [if_neg hs]
    have hV := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hu _).mpr hResult
    simpa only [Q, Int.cast_neg, Int.cast_one] using hV

/-- At a product of distinct inert primes sharing its successor depth,
the ordinary and strong Lucas components with parameters one and minus
one are equivalent. -/
theorem shared_inert_lucas_iff {N t e : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (ht : 0 < t)
    (hDepth : N + 1 = 2 ^ t * e) (he : Odd e)
    (hPrime : ∀ p ∈ S, p.Prime ∧ Odd p ∧ jacobiSym 5 p = -1)
    (hLocalDepth : ∀ p ∈ S, ∃ ep : ℕ, Odd ep ∧ p + 1 = 2 ^ t * ep) :
    OrdinaryLucas N 1 (-1) ↔ StrongLucas N 1 (-1) := by
  refine ⟨fun hOrd => ?_, strongLucas_implies_ordinaryLucas⟩
  let s := t - 1
  have hts : t = s + 1 := by dsimp [s]; omega
  have hStages (p : ℕ) (hp : p ∈ S) :
      if s = 0 then lucasU (1 : ZMod p) (-1) e = 0
      else lucasV (1 : ZMod p) (-1) (2 ^ s * e) = 0 := by
    have hpN : p ∣ N := hN.symm ▸ (show p ∣ ∏ r ∈ S, r from Finset.dvd_prod_of_mem id hp)
    obtain ⟨hpPrime, hpOdd, hpChar⟩ := hPrime p hp
    obtain ⟨ep, hep, hpShape⟩ := hLocalDepth p hp
    change lucasU (1 : ZMod N) (-1) (N + 1) = 0 at hOrd
    have hh := congrArg (ZMod.castHom hpN (ZMod p)) hOrd
    apply prime_inert_local_stage hpPrime hpOdd hpChar
      (by simpa only [hts] using hDepth) he (by simpa only [hts] using hpShape) hep
    simpa only [map_lucasU, map_one, map_neg, map_zero] using hh
  have hCast (w : ℤ) (hw : ∀ p ∈ S, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
    hN.symm ▸ intCast_zero_of_distinct_primes S w (fun p hp => (hPrime p hp).1) hw
  refine ⟨t, e, hDepth, he, ?_⟩
  by_cases hs : s = 0
  · left
    have hZero : ((lucasU (1 : ℤ) (-1) e : ℤ) : ZMod N) = 0 := by
      apply hCast
      intro p hp
      simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one, if_pos hs] using hStages p hp
    simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one] using hZero
  · refine Or.inr ⟨s, by omega, ?_⟩
    have hZero : ((lucasV (1 : ℤ) (-1) (2 ^ s * e) : ℤ) : ZMod N) = 0 := by
      apply hCast
      intro p hp
      simpa only [intCast_lucasV, Int.cast_neg, Int.cast_one, if_neg hs] using hStages p hp
    simpa only [intCast_lucasV, Int.cast_neg, Int.cast_one] using hZero

/-- The shared successor depth makes the two original Booleans with the
weak scalar stage equivalent at the actual first discriminant five. -/
theorem shared_inert_bpswWW_iff_bpswWS {N t e : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hg : InputGuards N 0) (ht : 0 < t)
    (hDepth : N + 1 = 2 ^ t * e) (he : Odd e)
    (hPrime : ∀ p ∈ S, p.Prime ∧ 5 < p ∧ Odd p ∧ jacobiSym 5 p = -1)
    (hLocalDepth : ∀ p ∈ S, ∃ ep : ℕ, Odd ep ∧ p + 1 = 2 ^ t * ep) :
    bpswWW N = true ↔ bpswWS N = true := by
  constructor
  · intro hWW
    apply (bpswWS_spec N).mpr
    rcases (bpswWW_spec N).mp hWW with hTwo | ⟨k, hg', hF, hL⟩
    · exact Or.inl hTwo
    · have hSel := selected_unique hg'.2.2.2.1 hg.2.2.2.1
      subst k
      have hQ : selfridgeQ 0 = -1 := by decide
      have hOrd : OrdinaryLucas N 1 (-1) := by
        simpa only [hQ, Int.cast_neg, Int.cast_one] using hL
      have hStrong := (shared_inert_lucas_iff hN ht hDepth he
        (fun p hp => ⟨(hPrime p hp).1, (hPrime p hp).2.2⟩) hLocalDepth).mp hOrd
      exact Or.inr ⟨0, hg, hF, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hStrong⟩
  · exact fun hWS => (bpswWW_spec N).mpr (acceptsWS_implies_WW ((bpswWS_spec N).mp hWS))

end BPSW.SharedInertStages

#check @BPSW.SharedInertStages.prime_inert_local_stage
#check @BPSW.SharedInertStages.shared_inert_lucas_iff
#check @BPSW.SharedInertStages.shared_inert_bpswWW_iff_bpswWS
#print axioms BPSW.SharedInertStages.prime_inert_local_stage
#print axioms BPSW.SharedInertStages.shared_inert_lucas_iff
#print axioms BPSW.SharedInertStages.shared_inert_bpswWW_iff_bpswWS
