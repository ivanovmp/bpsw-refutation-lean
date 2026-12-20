import BPSW.SharedInertStages
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.GCDMonoid.Finset

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace BPSW.SparseRow

/-- After paying the quotient of a neighbour by a single mark, its true
period divides the target index exactly when the mark is paid. -/
theorem period_dvd_iff_mark_dvd {m r H T : ℕ}
    (hPeriod : H ∣ m) (hPaid : m / r ∣ T)
    (hMark : r = 1 ∨ (r.Prime ∧ r ∣ m ∧ ¬ r ^ 2 ∣ m ∧ r ∣ H)) :
    H ∣ T ↔ r ∣ T := by
  rcases hMark with rfl | ⟨hr, hrm, hr2, hrH⟩
  · have hmT : m ∣ T := by simpa only [Nat.div_one] using hPaid
    exact ⟨fun _ => one_dvd _, fun _ => hPeriod.trans hmT⟩
  · have hCoprime : r.Coprime (m / r) := hr.coprime_iff_not_dvd.mpr (fun h => by
      have hh := Nat.mul_dvd_mul_left r h
      rw [Nat.mul_div_cancel' hrm, ← pow_two] at hh
      exact hr2 hh)
    refine ⟨hrH.trans, fun h => hPeriod.trans ?_⟩
    calc
      m = r * (m / r) := (Nat.mul_div_cancel' hrm).symm
      _ ∣ T := hCoprime.mul_dvd_of_dvd_of_dvd h hPaid

private theorem scalar_period_dvd_predecessor {p : ℕ} (hp : p.Prime) (hpOdd : Odd p) :
    orderOf (2 : ZMod p) ∣ p - 1 :=
  orderOf_dvd_iff_pow_eq_one.mpr (prime_implies_fermat2 hp (hpOdd.ne_two_of_dvd_nat (dvd_refl _)))

private theorem lucas_period_dvd_successor {p : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hpChar : jacobiSym 5 p = -1) : lucasRankMod 1 (-1) p (by simp) ∣ p + 1 := by
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  have hD5 : jacobiSym (1 - 4 * (-1)) p = -1 := by simpa using hpChar
  apply (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p (Nat.coprime_two_left.mpr hpOdd) (by simp) _).mp
  simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 (-1) hD5

/-- On an odd squarefree input, an ordinary component holds precisely
when each prime's actual period divides its index. -/
theorem squarefree_weak_rows_iff_periods {N : ℕ} (hSq : Squarefree N) (hOdd : Odd N) :
    (Fermat2 N ↔ ∀ p : ℕ, p.Prime → p ∣ N → orderOf (2 : ZMod p) ∣ N - 1) ∧
      (OrdinaryLucas N 1 (-1) ↔ ∀ p : ℕ, p.Prime → p ∣ N →
        lucasRankMod 1 (-1) p (by simp) ∣ N + 1) := by
  have hFac := (Nat.prod_primeFactors_of_squarefree hSq).symm
  have hCast (w : ℤ) (hw : ∀ p ∈ N.primeFactors, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
    hFac.symm ▸ intCast_zero_of_distinct_primes _ w (fun p hp => (Nat.mem_primeFactors.mp hp).1) hw
  have hRank (p : ℕ) (hpN : p ∣ N) :
      lucasU (1 : ZMod p) (-1) (N + 1) = 0 ↔ lucasRankMod 1 (-1) p (by simp) ∣ N + 1 := by
    simpa only [Int.cast_one, Int.cast_neg] using
      lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p
        (Nat.coprime_two_left.mpr (hOdd.of_dvd_nat hpN)) (by simp) (N + 1)
  constructor
  · constructor
    · intro hF p hp hpN
      have h := congrArg (ZMod.castHom hpN (ZMod p)) hF
      exact orderOf_dvd_of_pow_eq_one (by simpa only [map_pow, map_ofNat, map_one] using h)
    · intro hLocal
      have hZero : (((2 : ℤ) ^ (N - 1) - 1 : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
        simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using
          sub_eq_zero.mpr (orderOf_dvd_iff_pow_eq_one.mp (hLocal p hpPrime hpN))
      exact sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero)
  · constructor
    · intro hL p hp hpN
      change lucasU (1 : ZMod N) (-1) (N + 1) = 0 at hL
      have h := congrArg (ZMod.castHom hpN (ZMod p)) hL
      exact (hRank p hpN).mp (by simpa only [map_lucasU, map_one, map_neg, map_zero] using h)
    · intro hLocal
      have hZero : ((lucasU (1 : ℤ) (-1) (N + 1) : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
        simpa only [intCast_lucasU, Int.cast_one, Int.cast_neg] using
          (hRank p hpN).mpr (hLocal p hpPrime hpN)
      simpa only [intCast_lucasU, Int.cast_one, Int.cast_neg, OrdinaryLucas] using hZero

private theorem scalar_depth_one_of_three_mod_eight {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    (orderOf (2 : ZMod p)).factorization 2 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hChar : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hChar] at hEuler
  have hHalf : (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [show (p - 1) / 2 = p / 2 by omega]
    simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm
  have hF : (2 : ZMod p) ^ (2 ^ 1 * ((p - 1) / 2)) = 1 := by
    rw [pow_one, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact prime_implies_fermat2 hp hp2
  have hDepth := orderOf_odd_power_twoPart (2 : ZMod p)
    (Nat.odd_iff.mpr (show (p - 1) / 2 % 2 = 1 by omega)) hF
  rw [hHalf, orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg hp2] at hDepth
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  simpa only [pow_one] using hDepth.symm

/-- With the indicated residue class and inertness, weak and strong
agree separately in both rows. -/
theorem squarefree_weak_strong_rows_iff {N : ℕ}
    (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym 5 p = -1) :
    (Fermat2 N ↔ StrongMR2 N) ∧
      (OrdinaryLucas N 1 (-1) ↔ StrongLucas N 1 (-1)) := by
  have hN1 : 1 < N := by omega
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  constructor
  · refine ⟨fun hF => (strongMR2_iff_fermat2_and_prime_twoAdic hN1 hNOdd).mpr ⟨hF, 1, ?_⟩,
      strongMR2_implies_fermat2⟩
    exact fun p hp hpN => scalar_depth_one_of_three_mod_eight hp (hPrime p hp hpN).1
  · apply SharedInertStages.shared_inert_lucas_iff (S := N.primeFactors) (t := 2)
      (e := (N + 1) / 4) (Nat.prod_primeFactors_of_squarefree hSq).symm (by decide)
    · norm_num only [show (2 : ℕ) ^ 2 = 4 by decide]
      omega
    · exact Nat.odd_iff.mpr (by omega)
    · intro p hp
      obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨hpPrime, hNOdd.of_dvd_nat hpN, (hPrime p hpPrime hpN).2⟩
    · intro p hp
      obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      have hp8 := (hPrime p hpPrime hpN).1
      refine ⟨(p + 1) / 4, Nat.odd_iff.mpr (by omega), ?_⟩
      norm_num only [show (2 : ℕ) ^ 2 = 4 by decide]
      omega

private theorem original_bools_iff_weak_rows {N : ℕ} (hg : InputGuards N 0)
    (hRows : (Fermat2 N ↔ StrongMR2 N) ∧
      (OrdinaryLucas N 1 (-1) ↔ StrongLucas N 1 (-1))) :
    (bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (-1)) ∧
      (bpswSS N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (-1)) := by
  have hQ : selfridgeQ 0 = -1 := by decide
  have hWW : bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (-1) := by
    constructor
    · intro h
      rcases (bpswWW_spec N).mp h with hTwo | ⟨k, hg', hF, hL⟩
      · have := hg.1
        omega
      · have hSel := selected_unique hg'.2.2.2.1 hg.2.2.2.1
        subst k
        exact ⟨hF, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hL⟩
    · rintro ⟨hF, hL⟩
      exact (bpswWW_spec N).mpr (Or.inr ⟨0, hg, hF,
        by simpa only [hQ, Int.cast_neg, Int.cast_one] using hL⟩)
  refine ⟨hWW, ?_⟩
  constructor
  · exact fun h => hWW.mp ((bpswWW_spec N).mpr (acceptsSS_implies_WW ((bpswSS_spec N).mp h)))
  · rintro ⟨hF, hL⟩
    exact (bpswSS_spec N).mpr (Or.inr ⟨0, hg, hRows.1.mp hF,
      by simpa only [hQ, Int.cast_neg, Int.cast_one] using hRows.2.mp hL⟩)

/-- Full predecessors give the original strong scalar row. The original
WW and SS tests are both equivalent to paying the marked successors. -/
theorem sparse_successor_marks_iff {N : ℕ} (r : ℕ → ℕ)
    (hg : InputGuards N 0) (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p + 1) / r p ∣ N + 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → r p = 1 ∨
      ((r p).Prime ∧ r p ∣ p + 1 ∧ ¬ (r p) ^ 2 ∣ p + 1 ∧
        r p ∣ lucasRankMod 1 (-1) p (by simp))) :
    StrongMR2 N ∧
      (bpswWW N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N + 1) ∧
      (bpswSS N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N + 1) := by
  have hRows := squarefree_weak_strong_rows_iff hSq hN8 hPrime
  obtain ⟨hFiff, hLiff⟩ := squarefree_weak_rows_iff_periods hSq hg.2.1
  have hF : Fermat2 N := hFiff.mpr (fun p hp hpN =>
    (scalar_period_dvd_predecessor hp (hg.2.1.of_dvd_nat hpN)).trans (hPred p hp hpN))
  have hMarks : OrdinaryLucas N 1 (-1) ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N + 1 := by
    rw [hLiff]
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hpN
    exact period_dvd_iff_mark_dvd
      (lucas_period_dvd_successor hp (hg.2.1.of_dvd_nat hpN) (hPrime p hp hpN).2)
      (hPaid p hp hpN) (hMark p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_iff_weak_rows hg hRows
  exact ⟨hRows.1.mp hF, hWW.trans ((and_iff_right hF).trans hMarks),
    hSS.trans ((and_iff_right hF).trans hMarks)⟩

/-- Full successors give the original strong Lucas row. The original
WW and SS tests are both equivalent to paying the marked predecessors. -/
theorem sparse_predecessor_marks_iff {N : ℕ} (r : ℕ → ℕ)
    (hg : InputGuards N 0) (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p - 1) / r p ∣ N - 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → r p = 1 ∨
      ((r p).Prime ∧ r p ∣ p - 1 ∧ ¬ (r p) ^ 2 ∣ p - 1 ∧ r p ∣ orderOf (2 : ZMod p))) :
    StrongLucas N 1 (-1) ∧
      (bpswWW N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N - 1) ∧
      (bpswSS N = true ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N - 1) := by
  have hRows := squarefree_weak_strong_rows_iff hSq hN8 hPrime
  obtain ⟨hFiff, hLiff⟩ := squarefree_weak_rows_iff_periods hSq hg.2.1
  have hL : OrdinaryLucas N 1 (-1) := hLiff.mpr (fun p hp hpN =>
    (lucas_period_dvd_successor hp (hg.2.1.of_dvd_nat hpN) (hPrime p hp hpN).2).trans (hSucc p hp hpN))
  have hMarks : Fermat2 N ↔ ∀ p : ℕ, p.Prime → p ∣ N → r p ∣ N - 1 := by
    rw [hFiff]
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hpN
    exact period_dvd_iff_mark_dvd
      (scalar_period_dvd_predecessor hp (hg.2.1.of_dvd_nat hpN))
      (hPaid p hp hpN) (hMark p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_iff_weak_rows hg hRows
  exact ⟨hRows.2.mp hL, hWW.trans ((and_iff_left hL).trans hMarks),
    hSS.trans ((and_iff_left hL).trans hMarks)⟩

/-- Paying all the marks is a single divisibility by their least common
multiple over the prime factors. -/
theorem prime_marks_iff_lcm {N T : ℕ} (hN : N ≠ 0) (r : ℕ → ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ N → r p ∣ T) ↔ N.primeFactors.lcm r ∣ T := by
  rw [Finset.lcm_dvd_iff]
  exact ⟨fun h p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1,
    fun h p hp hpN => h p (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩)⟩

end BPSW.SparseRow

#check @BPSW.SparseRow.period_dvd_iff_mark_dvd
#check @BPSW.SparseRow.squarefree_weak_rows_iff_periods
#check @BPSW.SparseRow.squarefree_weak_strong_rows_iff
#check @BPSW.SparseRow.sparse_successor_marks_iff
#check @BPSW.SparseRow.sparse_predecessor_marks_iff
#check @BPSW.SparseRow.prime_marks_iff_lcm
#print axioms BPSW.SparseRow.period_dvd_iff_mark_dvd
#print axioms BPSW.SparseRow.squarefree_weak_rows_iff_periods
#print axioms BPSW.SparseRow.squarefree_weak_strong_rows_iff
#print axioms BPSW.SparseRow.sparse_successor_marks_iff
#print axioms BPSW.SparseRow.sparse_predecessor_marks_iff
#print axioms BPSW.SparseRow.prime_marks_iff_lcm
