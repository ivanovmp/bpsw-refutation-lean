import BPSW.ComponentDefinitions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum

/-!
An unrestricted necessary lifting condition for every prime-power divisor of
a Fermat probable prime. This uses the actual Fermat congruence, and does not
assume primality of the input or any Lucas property.
-/

namespace BPSW.ProofBranch

theorem fermat_primePower_lift {n b p E : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (hF : (b : ZMod n) ^ (n - 1) = 1) :
    (b : ZMod (p ^ E)) ^ (p - 1) = 1 := by
  have hlocal : (b : ZMod (p ^ E)) ^ (n - 1) = 1 := by
    have h := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hF
    simpa only [map_pow, map_natCast, map_one] using h
  have hunit : IsUnit (b : ZMod (p ^ E)) := by
    apply (isUnit_pow_iff (show n - 1 ≠ 0 by omega)).mp
    rw [hlocal]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hunit
  have hunitF : u ^ (n - 1) = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hlocal
  have horder : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hunitF
  have hEuler : orderOf u ∣ p ^ (E - 1) * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
    simpa only [Nat.totient_prime_pow hp hE] using h
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hcoprime : (n - 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr (Nat.coprime_one_left n)
  have horderp : (orderOf u).Coprime p := hcoprime.of_dvd_left horder
  have hsmall : orderOf u ∣ p - 1 :=
    ((horderp.pow_right (E - 1)).dvd_mul_left).mp hEuler
  have hsmallpow : u ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hsmall
  have h := congrArg (fun a : (ZMod (p ^ E))ˣ => (a : ZMod (p ^ E))) hsmallpow
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using h

theorem fermat2_primePower_lift {n p E : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (hF : Fermat2 n) :
    (2 : ZMod (p ^ E)) ^ (p - 1) = 1 :=
  fermat_primePower_lift hn hp hE hdiv hF

theorem fermat_primePower_iff {b p E : ℕ}
    (hp : p.Prime) (hE : 0 < E) :
    (b : ZMod (p ^ E)) ^ (p ^ E - 1) = 1 ↔
      (b : ZMod (p ^ E)) ^ (p - 1) = 1 := by
  constructor
  · intro hF
    exact fermat_primePower_lift (one_lt_pow₀ hp.one_lt hE.ne') hp hE dvd_rfl hF
  · intro hlocal
    obtain ⟨k, hk⟩ := Nat.sub_one_dvd_pow_sub_one p E
    rw [hk, pow_mul, hlocal, one_pow]

theorem fermat2_no_square_of_failed_lift {n p : ℕ}
    (hn : 1 < n) (hp : p.Prime)
    (hfailed : (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1) (hF : Fermat2 n) :
    ¬ p ^ 2 ∣ n := by
  intro hdiv
  exact hfailed (fermat2_primePower_lift hn hp (by omega) hdiv hF)

theorem fermat2_not_dvd_nine {n : ℕ} (hn : 1 < n) (hF : Fermat2 n) : ¬ 9 ∣ n := by
  exact fermat2_no_square_of_failed_lift (p := 3) hn (by decide)
    (by decide : (2 : ZMod (3 ^ 2)) ^ (3 - 1) ≠ 1) hF

theorem fermat2_not_dvd_fortynine {n : ℕ} (hn : 1 < n) (hF : Fermat2 n) : ¬ 49 ∣ n := by
  exact fermat2_no_square_of_failed_lift (p := 7) hn (by decide)
    (by decide : (2 : ZMod (7 ^ 2)) ^ (7 - 1) ≠ 1) hF

#print axioms fermat_primePower_lift
#print axioms fermat2_primePower_lift
#print axioms fermat_primePower_iff
#print axioms fermat2_no_square_of_failed_lift
#print axioms fermat2_not_dvd_nine
#print axioms fermat2_not_dvd_fortynine

end BPSW.ProofBranch
