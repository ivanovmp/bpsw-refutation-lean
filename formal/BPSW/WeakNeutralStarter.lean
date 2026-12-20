import BPSW.D5ProductCertificate
import BPSW.NeutralSubsetPruneMoment

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.WeakNeutralStarter

/-- On odd inputs the character of a Selfridge discriminant is constant
when the inputs agree modulo four and modulo its absolute value. -/
theorem selfridge_character_of_congruence {n a : ℕ} (j : ℕ)
    (hn : Odd n) (ha : Odd a) (hFour : n ≡ a [MOD 4])
    (hD : n ≡ a [MOD (selfridgeD j).natAbs]) :
    jacobiSym (selfridgeD j) n = jacobiSym (selfridgeD j) a := by
  let d := (selfridgeD j).natAbs
  have hd : Odd d := by dsimp [d]; rw [selfridgeD_natAbs]; exact Nat.odd_iff.mpr (by omega)
  have hFourCast : (n : ZMod 4) = (a : ZMod 4) :=
    (ZMod.natCast_eq_natCast_iff n a 4).mpr hFour
  have hChi₄ : ZMod.χ₄ (n : ZMod 4) = ZMod.χ₄ (a : ZMod 4) :=
    congrArg ZMod.χ₄ hFourCast
  have hNum : jacobiSym (n : ℤ) d = jacobiSym (a : ℤ) d := by
    apply jacobiSym.mod_left'
    rw [← Int.natCast_mod, ← Int.natCast_mod]
    exact congrArg (fun x : ℕ => (x : ℤ)) hD
  have hAbs : jacobiSym (d : ℤ) n = jacobiSym (d : ℤ) a := by
    rw [jacobiSym.quadratic_reciprocity' hd hn, jacobiSym.quadratic_reciprocity' hd ha, hNum]
    unfold qrSign
    rw [hChi₄]
  rcases Int.natAbs_eq (selfridgeD j) with hPos | hNeg
  · rw [hPos]
    exact hAbs
  · rw [hNeg, neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hn, jacobiSym.at_neg_one ha, hChi₄]
    exact congrArg (fun x : ℤ => ZMod.χ₄ (a : ZMod 4) * x) hAbs

private theorem input_guards_of_same_prefix {N k : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hPrefix : ∀ j < k, jacobiSym (selfridgeD j) N = 1)
    (hFinal : jacobiSym (selfridgeD k) N = -1)
    (hQ : Nat.Coprime (selfridgeQ k).natAbs N) : InputGuards N k := by
  have hCore : SelectedCore N k :=
    ⟨hFinal, fun j hj => by rw [hPrefix j hj]; norm_num⟩
  refine ⟨hN, hOdd, selectedCore_input_ne_square hCore, ⟨hCore, ?_⟩, hQ⟩
  intro j hj
  have hNonzero : jacobiSym (selfridgeD j) N ≠ 0 := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · rw [hPrefix j hj]
      norm_num
    · rw [hFinal]
      norm_num
  have hGcd : Int.gcd (selfridgeD j) N = 1 := by
    by_contra hBad
    exact hNonzero (jacobiSym.eq_zero_iff.mpr ⟨by omega, hBad⟩)
  have hNatGcd : (selfridgeD j).natAbs.gcd N = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hGcd
  unfold NoProperFactorAt
  rw [hNatGcd]
  omega

/-- A nonempty neutral subset with local scalar periods and Lucas zero
indices gives a composite acceptance of the original WW Boolean at the
starter's selector. -/
theorem weak_neutral_starter {a k M : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (haOdd : Odd a) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrefix : ∀ j < k, jacobiSym (selfridgeD j) a = 1)
    (hFinal : jacobiSym (selfridgeD k) a = -1)
    (haQ : Nat.Coprime (selfridgeQ k).natAbs a)
    (hMinus : a - 1 ∣ M) (hPlus : a + 1 ∣ M) (hFour : 4 ∣ M)
    (hDisc : ∀ j ≤ k, (selfridgeD j).natAbs ∣ M)
    (hPrime : ∀ p ∈ J, p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p)
    (h z : ℕ → ℕ)
    (hPeriods : ∀ p ∈ J, h p ∣ a - 1 ∧ z p ∣ a + 1 ∧ 0 < z p ∧
      (2 : ZMod p) ^ h p = 1 ∧ lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (z p) = 0)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD M]) :
    let N := a * ∏ p ∈ J, p
    InputGuards N k ∧ bpswWW N = true ∧ ¬ N.Prime := by
  let P := ∏ p ∈ J, p
  let N := a * P
  change InputGuards N k ∧ bpswWW N = true ∧ ¬ N.Prime
  have hPPos : 0 < P := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNPos : 0 < N := Nat.mul_pos ha.pos hPPos
  have hNThree : 3 ≤ N := by
    have hLe : a ≤ N := Nat.le_of_dvd hNPos (dvd_mul_right a P)
    have hTwo := ha.two_le
    have hOdd := Nat.odd_iff.mp haOdd
    omega
  have hPOdd : Odd P := Nat.coprime_two_left.mp
    (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (hPrime p hp).2.1))
  have hNOdd : Odd N := haOdd.mul hPOdd
  have hQ : Nat.Coprime (selfridgeQ k).natAbs N :=
    haQ.mul_right (Nat.Coprime.prod_right (fun p hp => (hPrime p hp).2.2))
  have hCong (m : ℕ) (hm : m ∣ M) : N ≡ a [MOD m] := by
    simpa only [N, P, mul_one] using (hNeutral.of_dvd hm).mul_left a
  have hSelect (j : ℕ) (hj : j ≤ k) :
      jacobiSym (selfridgeD j) N = jacobiSym (selfridgeD j) a :=
    selfridge_character_of_congruence j hNOdd haOdd (hCong 4 hFour)
      (hCong (selfridgeD j).natAbs (hDisc j hj))
  have hGuard : InputGuards N k := input_guards_of_same_prefix hNThree hNOdd
    (fun j hj => (hSelect j hj.le).trans (hPrefix j hj)) ((hSelect k le_rfl).trans hFinal) hQ
  have hMinusDiv : a - 1 ∣ N - 1 := by
    have hh := (hCong (a - 1) hMinus).sub hNPos ha.pos (Nat.ModEq.refl 1)
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hPlusDiv : a + 1 ∣ N + 1 := by
    have hh := (hCong (a + 1) hPlus).add_right 1
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hA2 : a ≠ 2 := by
    have hOdd := Nat.odd_iff.mp haOdd
    omega
  have hFac : N = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  have hFacPrime (p : ℕ) (hp : p ∈ insert a J) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ha
    · exact (hPrime p hpJ).1
  have hLocal (p : ℕ) (hp : p ∈ insert a J) :
      ∃ (H Z : ℕ), H ∣ N - 1 ∧ Z ∣ N + 1 ∧ Odd p ∧
        Nat.Coprime (selfridgeQ k).natAbs p ∧
        (2 : ZMod p) ^ H = 1 ∧ lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) Z = 0 := by
    rcases Finset.mem_insert.mp hp with hpA | hpJ
    · subst p
      have hJ' : jacobiSym (1 - 4 * selfridgeQ k) a = -1 := by
        rwa [selfridge_discriminant]
      exact ⟨a - 1, a + 1, hMinusDiv, hPlusDiv, haOdd, haQ, prime_implies_fermat2 ha hA2,
        prime_ordinaryLucas_of_jacobi ha hA2 (selfridgeQ k) hJ'⟩
    · obtain ⟨hH, hZ, _, hF, hL⟩ := hPeriods p hpJ
      exact ⟨h p, z p, hH.trans hMinusDiv, hZ.trans hPlusDiv, (hPrime p hpJ).2.1,
        (hPrime p hpJ).2.2, hF, hL⟩
  have hTransport (w : ℤ) (hw : ∀ p ∈ insert a J, (w : ZMod p) = 0) :
      (w : ZMod N) = 0 := hFac.symm ▸ intCast_zero_of_distinct_primes _ _ hFacPrime hw
  have hScalar : Fermat2 N := by
    have hZero : (((2 : ℤ) ^ (N - 1) - 1 : ℤ) : ZMod N) = 0 := by
      apply hTransport
      intro p hp
      obtain ⟨H, _, hDiv, _, _, _, hF, _⟩ := hLocal p hp
      push_cast
      apply sub_eq_zero.mpr
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hF).trans
        hDiv)
    push_cast at hZero
    exact sub_eq_zero.mp hZero
  have hLucas : OrdinaryLucas N 1 (selfridgeQ k : ZMod N) := by
    have hZero : ((lucasU (1 : ℤ) (selfridgeQ k) (N + 1) : ℤ) : ZMod N) = 0 := by
      apply hTransport
      intro p hp
      obtain ⟨_, Z, _, hDiv, hpOdd, hQp, _, hL⟩ := hLocal p hp
      rw [intCast_lucasU, Int.cast_one]
      have hTwo : IsUnit (2 : ZMod p) :=
        (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hpOdd)
      have hUnit := intCast_isUnit_of_coprime (selfridgeQ k) p hQp
      have hRank := (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit Z).mp hL
      exact (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mpr (hRank.trans hDiv)
    simpa only [intCast_lucasU, Int.cast_one, OrdinaryLucas] using hZero
  obtain ⟨p, hp⟩ := hJ
  have hpDiv : p ∣ P := Finset.dvd_prod_of_mem id hp
  have hPOne : 1 < P := (hPrime p hp).1.one_lt.trans_le (Nat.le_of_dvd hPPos hpDiv)
  refine ⟨hGuard, (bpswWW_spec N).mpr (Or.inr ⟨k, hGuard, hScalar, hLucas⟩), ?_⟩
  exact Nat.not_prime_mul ha.ne_one hPOne.ne'

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The moment condition on a pool of primes supplies the neutral subset
for the original WW starter criterion. -/
theorem weak_neutral_starter_of_pruned_moment {a k M : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (haOdd : Odd a) (haS : a ∉ S)
    (hPrefix : ∀ j < k, jacobiSym (selfridgeD j) a = 1)
    (hFinal : jacobiSym (selfridgeD k) a = -1)
    (haQ : Nat.Coprime (selfridgeQ k).natAbs a)
    (hMinus : a - 1 ∣ M) (hPlus : a + 1 ∣ M) (hFour : 4 ∣ M)
    (hDisc : ∀ j ≤ k, (selfridgeD j).natAbs ∣ M)
    (hPrime : ∀ p ∈ S, p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p)
    (h z : ℕ → ℕ)
    (hPeriods : ∀ p ∈ S, h p ∣ a - 1 ∧ z p ∣ a + 1 ∧ 0 < z p ∧
      (2 : ZMod p) ^ h p = 1 ∧ lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (z p) = 0)
    (g : ℕ → G) (φ : G →* (ZMod M)ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod M) = (p : ZMod M))
    (m t B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (t + 1)) (hSize : m + t * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      (∑ i ∈ S, ‖∑ j ∈ Finset.range K, χ (Additive.ofMul (g i)) ^ j‖ ^ 2) ≤
        (K : ℝ) ^ 2 * (m : ℝ) -
          2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    ∃ J : Finset ℕ, J ⊆ S ∧ J.Nonempty ∧ (∏ p ∈ J, p) ≡ 1 [MOD M] ∧
      let N := a * ∏ p ∈ J, p
      InputGuards N k ∧ bpswWW N = true ∧ ¬ N.Prime := by
  obtain ⟨J, hJS, hJ, hNeutral⟩ := NeutralSubsetPruneMoment.exists_neutral_subset_of_pruned_moment
    S g m t B K hK hGroup hSize hGrowth hBudget hMoment
  let ρ : G →* ZMod M := (Units.coeHom (ZMod M)).comp φ
  have hReduce : ((∏ p ∈ J, p : ℕ) : ZMod M) = 1 := calc
    ((∏ p ∈ J, p : ℕ) : ZMod M) = ∏ p ∈ J, (p : ZMod M) := Nat.cast_prod (fun p : ℕ => p) J
    _ = ∏ p ∈ J, ρ (g p) := Finset.prod_congr rfl fun p hp => (hLabels p (hJS hp)).symm
    _ = ρ (∏ p ∈ J, g p) := (map_prod ρ g J).symm
    _ = 1 := by rw [hNeutral, map_one]
  have hResidue : (∏ p ∈ J, p) ≡ 1 [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa only [Nat.cast_one] using hReduce)
  exact ⟨J, hJS, hJ, hResidue, weak_neutral_starter ha haOdd (fun h => haS (hJS h)) hJ
    hPrefix hFinal haQ hMinus hPlus hFour hDisc (fun p hp => hPrime p (hJS hp))
    h z (fun p hp => hPeriods p (hJS hp)) hResidue⟩

end BPSW.WeakNeutralStarter

#check @BPSW.WeakNeutralStarter.selfridge_character_of_congruence
#check @BPSW.WeakNeutralStarter.weak_neutral_starter
#check @BPSW.WeakNeutralStarter.weak_neutral_starter_of_pruned_moment
#print axioms BPSW.WeakNeutralStarter.selfridge_character_of_congruence
#print axioms BPSW.WeakNeutralStarter.weak_neutral_starter
#print axioms BPSW.WeakNeutralStarter.weak_neutral_starter_of_pruned_moment
