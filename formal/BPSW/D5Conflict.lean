import BPSW.Acceptances
import Mathlib.GroupTheory.OrderOfElement

namespace BPSW

/-- A first choice D=5 is incompatible with n=1 modulo 5. -/
theorem selectedD5_not_one_mod_five {n : ℕ} (hodd : Odd n)
    (hsel : SelectedCore n 0) : n % 5 ≠ 1 := by
  intro hmod
  have hJ : jacobiSym (5 : ℤ) n = -1 := by simpa [selfridgeD] using hsel.1
  have hrec : jacobiSym (5 : ℤ) n = jacobiSym (n : ℤ) 5 := by
    simpa using jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) hodd
  rw [hrec, jacobiSym.mod_left] at hJ
  have hmodInt : (n : ℤ) % (5 : ℕ) = 1 := by exact_mod_cast hmod
  rw [hmodInt, jacobiSym.one_left] at hJ
  norm_num at hJ

/-- An order carrying the prime 5 cannot divide n-1 when D=5 was selected. -/
theorem d5_fermat_order_conflict {n p : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hsel : SelectedCore n 0) (hF : Fermat2 n) (hdiv : p ∣ n)
    (horder : 5 ∣ orderOf (2 : ZMod p)) : False := by
  have hlocal : (2 : ZMod p) ^ (n - 1) = 1 := by
    have h := congrArg (ZMod.castHom hdiv (ZMod p)) hF
    simpa only [map_pow, map_ofNat, map_one] using h
  have hd : orderOf (2 : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hlocal
  have hfive : 5 ∣ n - 1 := horder.trans hd
  have hnmod : n % 5 = 1 := by omega
  exact selectedD5_not_one_mod_five hodd hsel hnmod

theorem five_dvd_order_61681 : 5 ∣ orderOf (2 : ZMod 61681) := by
  have h40 : orderOf (2 : ZMod 61681) ∣ 40 :=
    orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 61681) ^ 40 = 1)
  by_contra hnot
  have hcop : (orderOf (2 : ZMod 61681)).Coprime 5 :=
    ((Nat.prime_five.coprime_iff_not_dvd).mpr hnot).symm
  have h8 : orderOf (2 : ZMod 61681) ∣ 8 := (hcop.dvd_mul_left).mp h40
  have hpow : (2 : ZMod 61681) ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp h8
  exact (by decide : (2 : ZMod 61681) ^ 8 ≠ 1) hpow

/-- This eliminates every multiple of 61681 in the D=5 branch, with no input bound. -/
theorem no_weak_D5_multiple_61681 {n : ℕ} (hguards : InputGuards n 0)
    (hF : Fermat2 n) : ¬ 61681 ∣ n := by
  intro hdiv
  exact d5_fermat_order_conflict hguards.1 hguards.2.1 hguards.2.2.2.1.1
    hF hdiv five_dvd_order_61681

#print axioms d5_fermat_order_conflict
#print axioms no_weak_D5_multiple_61681

end BPSW
