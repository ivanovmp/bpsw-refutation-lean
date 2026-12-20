import BPSW.ComponentDefinitions
import Mathlib.Tactic.Ring

namespace BPSW

section LucasIdentities

variable {R : Type*} [CommRing R] (P Q : R)

/-- Addition identity derived from the defining U recurrence. -/
theorem lucasU_add_succ (m n : ℕ) :
    lucasU P Q (m + n + 1) =
      lucasU P Q (m + 1) * lucasU P Q (n + 1) -
        Q * lucasU P Q m * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      rw [show m + 1 + 1 = m + 2 by omega, lucasU_step]
      simp [lucasU_step]
      ring
  | more n h₀ h₁ =>
      have hindex : m + (n + 2) + 1 = (m + n + 1) + 2 := by omega
      rw [hindex, lucasU_step]
      rw [show m + n + 1 + 1 = m + (n + 1) + 1 by omega, h₁, h₀]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, lucasU_step P Q (n + 1),
        lucasU_step P Q n]
      ring

/-- The independently defined V sequence is expressed in terms of U. -/
theorem lucasV_eq (n : ℕ) :
    lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [lucasU_step]; ring
  | more n h₀ h₁ =>
      rw [lucasV_step, h₁, h₀]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, lucasU_step P Q (n + 1),
        lucasU_step P Q n]
      ring

/-- The doubling identity holds in every commutative ring, including ZMod n. -/
theorem lucasU_double (m : ℕ) :
    lucasU P Q (2 * m) = lucasU P Q m * lucasV P Q m := by
  cases m with
  | zero => simp
  | succ k =>
      rw [show 2 * (k + 1) = (k + 1) + k + 1 by omega, lucasU_add_succ,
        lucasV_eq]
      rw [show k + 1 + 1 = k + 2 by omega, lucasU_step]
      ring

/-- Once U vanishes, it vanishes at every iterated doubled index. -/
theorem lucasU_zero_mul_pow_two (m k : ℕ) (hm : lucasU P Q m = 0) :
    lucasU P Q (2 ^ k * m) = 0 := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
      rw [pow_succ, show 2 ^ k * 2 * m = 2 * (2 ^ k * m) by ring,
        lucasU_double, ih, zero_mul]

/-- Every V branch of the strong Lucas test forces the final U condition. -/
theorem lucasV_zero_implies_lucasU_zero (e r t : ℕ) (hrt : r < t)
    (hv : lucasV P Q (2 ^ r * e) = 0) :
    lucasU P Q (2 ^ t * e) = 0 := by
  have hz : lucasU P Q (2 ^ (r + 1) * e) = 0 := by
    rw [pow_succ, show 2 ^ r * 2 * e = 2 * (2 ^ r * e) by ring,
      lucasU_double, hv, mul_zero]
  have h := lucasU_zero_mul_pow_two P Q (2 ^ (r + 1) * e) (t - (r + 1)) hz
  have ht : t - (r + 1) + (r + 1) = t := by omega
  simpa only [← mul_assoc, ← pow_add, ht] using h

end LucasIdentities

theorem strongLucas_implies_ordinaryLucas {n : ℕ} {P Q : ZMod n}
    (h : StrongLucas n P Q) : OrdinaryLucas n P Q := by
  rcases h with ⟨t, e, hne, _he, hU | ⟨r, hrt, hV⟩⟩
  · unfold OrdinaryLucas
    rw [hne]
    exact lucasU_zero_mul_pow_two P Q e t hU
  · unfold OrdinaryLucas
    rw [hne]
    exact lucasV_zero_implies_lucasU_zero P Q e r t hrt hV

section MRIdentity

variable {R : Type*} [CommRing R]

/-- The original strong exponent condition implies its Fermat condition. -/
theorem strong_power_implies_fermat (a : R) (s d : ℕ)
    (h : a ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ a ^ (2 ^ r * d) = -1) :
    a ^ (2 ^ s * d) = 1 := by
  rcases h with h | ⟨r, hrs, h⟩
  · rw [mul_comm (2 ^ s) d, pow_mul, h, one_pow]
  · have hsq : a ^ (2 ^ (r + 1) * d) = 1 := by
      rw [pow_succ, show 2 ^ r * 2 * d = (2 ^ r * d) * 2 by ring,
        pow_mul, h]
      ring
    have hs : (r + 1) + (s - (r + 1)) = s := by omega
    have hexp : 2 ^ s * d = (2 ^ (r + 1) * d) * 2 ^ (s - (r + 1)) := by
      calc
        2 ^ s * d = 2 ^ ((r + 1) + (s - (r + 1))) * d := by rw [hs]
        _ = (2 ^ (r + 1) * d) * 2 ^ (s - (r + 1)) := by rw [pow_add]; ring
    rw [hexp, pow_mul, hsq, one_pow]

end MRIdentity

theorem strongMR2_implies_fermat2 {n : ℕ} (h : StrongMR2 n) : Fermat2 n := by
  rcases h with ⟨s, d, hnd, _hd, h⟩
  unfold Fermat2
  rw [hnd]
  exact strong_power_implies_fermat (2 : ZMod n) s d h

#print axioms lucasU_double
#print axioms lucasV_zero_implies_lucasU_zero
#print axioms strongLucas_implies_ordinaryLucas
#print axioms strongMR2_implies_fermat2

end BPSW
