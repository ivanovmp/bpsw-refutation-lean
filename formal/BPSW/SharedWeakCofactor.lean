import BPSW.SharedNeighbourStarter

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.SharedWeakCofactor

private theorem scalar_annihilates_of_pred_dvd {a m : ℕ} (ha : a.Prime) (haOdd : Odd a)
    (hDiv : a - 1 ∣ m) : (2 : ZMod a) ^ m = 1 := by
  have ha2 := haOdd.ne_two_of_dvd_nat (dvd_refl a)
  have hPrime : (2 : ZMod a) ^ (a - 1) = 1 := prime_implies_fermat2 ha ha2
  obtain ⟨l, hl⟩ := hDiv
  rw [hl, pow_mul, hPrime, one_pow]

private theorem lucas_annihilates_of_succ_dvd {a m : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1)
    (hDiv : a + 1 ∣ m) : lucasU (1 : ZMod a) (-1) m = 0 := by
  have ha2 := haOdd.ne_two_of_dvd_nat (dvd_refl a)
  have hD5 : jacobiSym (1 - 4 * (-1)) a = -1 := by simpa using haChar
  have hPrime : lucasU (1 : ZMod a) (-1) (a + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_neg, Int.cast_one] using
      prime_ordinaryLucas_of_jacobi ha ha2 (-1) hD5
  have hTwo : IsUnit (2 : ZMod a) :=
    (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr haOdd)
  have hUnit : IsUnit (-1 : ZMod a) := isUnit_one.neg
  have hRank := (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mp hPrime
  exact (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mpr (hRank.trans hDiv)

/-- A divisor of the predecessor removed from the required period is
restored by multiplying the index by that divisor. -/
theorem scalar_lift_of_pred_quotient_dvd {a P q : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (hq : q ∣ a - 1)
    (hDiv : (a - 1) / q ∣ P - 1) :
    (2 : ZMod a) ^ (q * (P - 1)) = 1 := by
  apply scalar_annihilates_of_pred_dvd ha haOdd
  calc
    a - 1 = q * ((a - 1) / q) := (Nat.mul_div_cancel' hq).symm
    _ ∣ q * (P - 1) := Nat.mul_dvd_mul_left q hDiv

/-- A divisor of the successor removed from the required index is
restored by multiplying the Lucas index by that divisor. -/
theorem lucas_lift_of_succ_quotient_dvd {a P q : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1)
    (hq : q ∣ a + 1) (hDiv : (a + 1) / q ∣ P - 1) :
    lucasU (1 : ZMod a) (-1) (q * (P - 1)) = 0 := by
  apply lucas_annihilates_of_succ_dvd ha haOdd haChar
  calc
    a + 1 = q * ((a + 1) / q) := (Nat.mul_div_cancel' hq).symm
    _ ∣ q * (P - 1) := Nat.mul_dvd_mul_left q hDiv

/-- At odd inert factors satisfying the neighbouring divisibilities,
the two weak components of the cofactor are already paid. The original
WW test with first discriminant five is equivalent to the two reduced
congruences at the additional prime. -/
theorem shared_weak_cofactor_iff {a : ℕ} {J : Finset ℕ}
    (ha : a.Prime) (ha5 : 5 < a) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1)
    (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ 5 < p ∧ Odd p ∧ jacobiSym 5 p = -1)
    (hResidue : (∏ p ∈ J, p) ≡ 1 [MOD 5])
    (hNeighbours : ∀ p ∈ J, p - 1 ∣ a * (∏ q ∈ J, q) - 1 ∧
      p + 1 ∣ a * (∏ q ∈ J, q) + 1) :
    let P := ∏ p ∈ J, p
    let N := a * P
    InputGuards N 0 ∧ ¬ N.Prime ∧
      (bpswWW N = true ↔ (2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0) := by
  let P := ∏ p ∈ J, p
  let N := a * P
  change InputGuards N 0 ∧ ¬ N.Prime ∧
    (bpswWW N = true ↔ (2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0)
  have hP : 0 < P := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNPos : 0 < N := Nat.mul_pos ha.pos hP
  have haN : a ∣ N := dvd_mul_right a P
  have hN3 : 3 ≤ N := (by omega : 3 ≤ a).trans (Nat.le_of_dvd hNPos haN)
  have hPOdd : Odd P := Nat.coprime_two_left.mp
    (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (hPrime p hp).2.2.1))
  have hNOdd : Odd N := haOdd.mul hPOdd
  have hMod5 : N ≡ a [MOD 5] := by simpa only [N, P, mul_one] using hResidue.mul_left a
  have hSame : jacobiSym (N : ℤ) 5 = jacobiSym (a : ℤ) 5 := by
    apply jacobiSym.mod_left'
    rw [← Int.natCast_mod, ← Int.natCast_mod]
    exact congrArg (fun x : ℕ => (x : ℤ)) hMod5
  have hNChar : jacobiSym 5 N = -1 := calc
    jacobiSym 5 N = jacobiSym (N : ℤ) 5 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) hNOdd
    _ = jacobiSym (a : ℤ) 5 := hSame
    _ = jacobiSym 5 a :=
      (jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) haOdd).symm
    _ = -1 := haChar
  have hGuard := d5_inputGuards_of_jacobi_neg_one hN3 hNOdd hNChar
  have hZeroQ : selfridgeQ 0 = -1 := by decide
  have hFac : N = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  have hPrimeAll (p : ℕ) (hp : p ∈ insert a J) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ha
    · exact (hPrime p hpJ).1
  have hComposite : ¬ N.Prime := by
    rw [hFac]
    apply distinct_prime_product_not_prime _ hPrimeAll
    rw [Finset.card_insert_of_notMem haJ]
    have := Finset.card_pos.mpr hJ
    omega
  have hWWLocal : bpswWW N = true ↔
      (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0 := by
    constructor
    · intro hWW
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
    · intro hLocal
      have hAll (p : ℕ) (hp : p ∈ insert a J) :
          (2 : ZMod p) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod p) (-1) (N + 1) = 0 := by
        rcases Finset.mem_insert.mp hp with hpA | hpJ
        · subst p
          exact hLocal
        · obtain ⟨hpPrime, _, hpOdd, hpChar⟩ := hPrime p hpJ
          exact ⟨scalar_annihilates_of_pred_dvd hpPrime hpOdd (hNeighbours p hpJ).1,
            lucas_annihilates_of_succ_dvd hpPrime hpOdd hpChar (hNeighbours p hpJ).2⟩
      have hCast (w : ℤ) (hw : ∀ p ∈ insert a J, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
        hFac.symm ▸ intCast_zero_of_distinct_primes _ w hPrimeAll hw
      have hF : Fermat2 N := by
        have hZero : (((2 : ℤ) ^ (N - 1) - 1 : ℤ) : ZMod N) = 0 := by
          apply hCast
          intro p hp
          simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using
            sub_eq_zero.mpr (hAll p hp).1
        exact sub_eq_zero.mp (by simpa only
          [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero)
      have hL : OrdinaryLucas N 1 (selfridgeQ 0 : ZMod N) := by
        have hZero : ((lucasU (1 : ℤ) (-1) (N + 1) : ℤ) : ZMod N) = 0 := by
          apply hCast
          intro p hp
          simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one] using (hAll p hp).2
        simpa only [intCast_lucasU, Int.cast_neg, Int.cast_one, OrdinaryLucas, hZeroQ] using hZero
      exact (bpswWW_spec N).mpr (Or.inr ⟨0, hGuard, hF, hL⟩)
  exact ⟨hGuard, hComposite, hWWLocal.trans
    (SharedNeighbourStarter.local_weak_at_prime_iff_cofactor_index ha haOdd haChar hP)⟩

end BPSW.SharedWeakCofactor

#check @BPSW.SharedWeakCofactor.scalar_lift_of_pred_quotient_dvd
#check @BPSW.SharedWeakCofactor.lucas_lift_of_succ_quotient_dvd
#check @BPSW.SharedWeakCofactor.shared_weak_cofactor_iff
#print axioms BPSW.SharedWeakCofactor.scalar_lift_of_pred_quotient_dvd
#print axioms BPSW.SharedWeakCofactor.lucas_lift_of_succ_quotient_dvd
#print axioms BPSW.SharedWeakCofactor.shared_weak_cofactor_iff
