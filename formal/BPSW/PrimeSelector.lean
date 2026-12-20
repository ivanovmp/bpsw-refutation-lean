import BPSW.Selfridge
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! A bounded termination proof for the exact Selfridge selector on odd primes. -/

namespace BPSW

/-- A nonresidue appears before index 2p in the actual Selfridge sequence.
Only the positive subsequence 5,9,13,... is needed for this bound. -/
theorem prime_exists_selfridge_nonresidue_lt {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : ∃ j : ℕ, j < 2 * p ∧ jacobiSym (selfridgeD j) p = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero htwo htwo
  let a : ZMod p := (x - 1) / 4
  have ha : 4 * a + 1 = x := by
    calc
      4 * a + 1 = a * 4 + 1 := by ring
      _ = x := by rw [div_mul_cancel₀ (x - 1) hfour]; ring
  let k : ℕ := a.val
  have hkcast : (k : ZMod p) = a := ZMod.natCast_zmod_val a
  have hk0 : k ≠ 0 := by
    intro hk
    have ha0 : a = 0 := by rw [← hkcast, hk]; simp
    have hx1 : x = 1 := by rw [ha0] at ha; simpa using ha.symm
    apply hx
    rw [hx1]
    exact ⟨1, by simp⟩
  have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkp : k < p := ZMod.val_lt a
  have hmag : 2 * (2 * (k - 1)) + 5 = 4 * k + 1 := by omega
  have hD : selfridgeD (2 * (k - 1)) = (4 * k + 1 : ℕ) := by
    unfold selfridgeD
    rw [hmag, pow_mul]
    norm_num
  have hDcast : (selfridgeD (2 * (k - 1)) : ZMod p) = x := by
    rw [hD]
    push_cast
    rw [hkcast]
    exact ha
  refine ⟨2 * (k - 1), by omega, ?_⟩
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  rwa [hDcast]

/-- The proper-gcd early rejection is safe on a prime input. -/
theorem prime_noProperFactorAt {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    NoProperFactorAt p j := by
  intro h
  have hd : (selfridgeD j).natAbs.gcd p ∣ p := Nat.gcd_dvd_right _ _
  rcases hp.eq_one_or_self_of_dvd _ hd with hg | hg
  · omega
  · omega

/-- On every odd prime, the guarded selector reaches a unique first parameter
before index 2p, and every earlier proper-gcd guard succeeds. -/
theorem prime_exists_selected_lt {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ j : ℕ, j < 2 * p ∧ Selected p j := by
  classical
  obtain ⟨j, hjlt, hj⟩ := prime_exists_selfridge_nonresidue_lt hp hp2
  have hex : ∃ k, jacobiSym (selfridgeD k) p = -1 := ⟨j, hj⟩
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hj) hjlt, ?_⟩
  constructor
  · exact ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  · intro k _hk
    exact prime_noProperFactorAt hp k

/-- A selected discriminant cannot have Q = 0 modulo a prime: that would
make D = 1, contradicting its nonsquare Jacobi value. -/
theorem prime_selectedCore_Q_ne_zero {p k : ℕ} (hp : Nat.Prime p)
    (hk : SelectedCore p k) : (selfridgeQ k : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hQ
  have hdisc := congrArg (fun z : ℤ => (z : ZMod p)) (selfridge_discriminant k)
  push_cast at hdisc
  rw [hQ] at hdisc
  have hD : (selfridgeD k : ZMod p) = 1 := by simpa using hdisc.symm
  have hnonsquare := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hk.1
  apply hnonsquare
  rw [hD]
  exact ⟨1, by simp⟩

theorem prime_selectedCore_Q_coprime {p k : ℕ} (hp : Nat.Prime p)
    (hk : SelectedCore p k) : (selfridgeQ k).natAbs.gcd p = 1 := by
  change Nat.Coprime (selfridgeQ k).natAbs p
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  apply prime_selectedCore_Q_ne_zero hp hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdiv)

#print axioms prime_exists_selfridge_nonresidue_lt
#print axioms prime_noProperFactorAt
#print axioms prime_exists_selected_lt
#print axioms prime_selectedCore_Q_ne_zero
#print axioms prime_selectedCore_Q_coprime

end BPSW
