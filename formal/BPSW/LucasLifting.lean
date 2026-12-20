import BPSW.PrimeLucas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Star.Basic

/-!
Prime-square Lucas lifting. The argument derives its local unit and order
conditions from the original Lucas recurrence and actual congruences.
-/

namespace BPSW

open QuadraticAlgebra

theorem map_lucasU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P Q : R) (k : ℕ) : f (lucasU P Q k) = lucasU (f P) (f Q) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h₀ h₁ => simp only [lucasU_step, map_sub, map_mul, h₀, h₁]

theorem intCast_lucasU (P Q : ℤ) (m k : ℕ) :
    ((lucasU P Q k : ℤ) : ZMod m) = lucasU (P : ZMod m) (Q : ZMod m) k :=
  map_lucasU (Int.castRingHom (ZMod m)) P Q k

theorem intCast_isUnit_of_coprime (Q : ℤ) (m : ℕ)
    (hQ : Q.natAbs.Coprime m) : IsUnit (Q : ZMod m) := by
  have habs : IsUnit (Q.natAbs : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hQ
  rcases Int.natAbs_eq Q with hQpos | hQneg
  · rw [hQpos, Int.cast_natCast]
    exact habs
  · rw [hQneg, Int.cast_neg, Int.cast_natCast]
    exact habs.neg

theorem quad_sub_star {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) :
    z - star z = algebraMap R _ z.im *
      (2 * (omega : QuadraticAlgebra R a b) - algebraMap R _ b) := by
  ext <;> simp [algebraMap_eq, omega] <;> ring

theorem quad_eq_star_of_im_zero {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) (hz : z.im = 0) : z = star z := by
  ext <;> simp [hz]

theorem quad_im_zero_of_eq_star {R : Type*} [CommRing R] {a b : R}
    (h2 : IsUnit (2 : R)) (z : QuadraticAlgebra R a b) (hz : z = star z) :
    z.im = 0 := by
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [im_star] at hi
  apply h2.mul_left_cancel
  rw [mul_zero, two_mul]
  exact eq_neg_iff_add_eq_zero.mp hi

/-- The binomial expansion truncates after its linear term for a square-zero increment. -/
theorem add_pow_succ_of_square_zero {R : Type*} [CommRing R]
    (a x : R) (hx : x ^ 2 = 0) (k : ℕ) :
    (a + x) ^ (k + 1) = a ^ (k + 1) + (k + 1 : ℕ) * a ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (a + x) ^ (k + 1 + 1) = (a + x) ^ (k + 1) * (a + x) := pow_succ _ _
        _ = a ^ (k + 1 + 1) + (k + 1 + 1 : ℕ) * a ^ (k + 1) * x +
            (k + 1 : ℕ) * a ^ k * x ^ 2 := by
              rw [ih]
              push_cast
              simp only [pow_succ]
              ring
        _ = a ^ (k + 1 + 1) + (k + 1 + 1 : ℕ) * a ^ (k + 1) * x := by
          rw [hx]
          ring

/-- Equality modulo a square-zero ideal lifts after taking an annihilating power. -/
theorem pow_eq_of_square_zero_sub {R : Type*} [CommRing R]
    (a b : R) (p : ℕ) (hp : 0 < p)
    (hsq : (a - b) ^ 2 = 0) (hann : (p : R) * (a - b) = 0) : a ^ p = b ^ p := by
  have h := add_pow_succ_of_square_zero b (a - b) hsq (p - 1)
  have hp' : p - 1 + 1 = p := by omega
  rw [hp', show b + (a - b) = a by ring] at h
  rw [h]
  have hz : (p : R) * b ^ (p - 1) * (a - b) = 0 := by
    calc
      (p : R) * b ^ (p - 1) * (a - b) = b ^ (p - 1) * ((p : R) * (a - b)) := by ring
      _ = 0 := by rw [hann, mul_zero]
  rw [hz, add_zero]

/-- Cancelling a prime factor from the exponent uses the actual unit orders. -/
theorem units_pow_eq_of_coprime {A : Type*} [CommMonoid A]
    (u v : Aˣ) (m p z : ℕ) (hm : m.Coprime p)
    (huv : u ^ m = v ^ m) (hlift : u ^ (p * z) = v ^ (p * z)) :
    u ^ z = v ^ z := by
  let g : Aˣ := u / v
  have hgm : g ^ m = 1 := by simpa only [g, div_pow, div_eq_one] using huv
  have hgl : g ^ (p * z) = 1 := by simpa only [g, div_pow, div_eq_one] using hlift
  have hom : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgm
  have hol : orderOf g ∣ p * z := orderOf_dvd_of_pow_eq_one hgl
  have hoc : (orderOf g).Coprime p := hm.of_dvd_left hom
  have hoz : orderOf g ∣ z := hoc.dvd_mul_left.mp hol
  have hgz : g ^ z = 1 := orderOf_dvd_iff_pow_eq_one.mp hoz
  simpa only [g, div_pow, div_eq_one] using hgz

/-- If an ordinary Lucas congruence holds at an index coprime to p, then any
residual Lucas zero modulo p already lifts to p². This is valid for all P,Q. -/
theorem lucas_square_lift_of_residual_zero {p m z : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p)
    (hmain : lucasU (P : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) m = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) z = 0 := by
  let R := ZMod (p ^ 2)
  let A := QuadraticAlgebra R (-(Q : R)) (P : R)
  let f : R →+* A := algebraMap R A
  let w : A := omega
  have h2R : IsUnit (2 : R) := by
    apply (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right 2
  have hQR : IsUnit (Q : R) := intCast_isUnit_of_coprime Q (p ^ 2) (hQ.pow_right 2)
  have hw : IsUnit w := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    simpa [w, QuadraticAlgebra.norm_def, omega] using hQR
  have hwstar : IsUnit (star w) := hw.star
  obtain ⟨u, hu⟩ := hw
  obtain ⟨v, hv⟩ := hwstar
  have him : (w ^ m).im = 0 := by
    rw [← lucasU_eq_im_omega_pow]
    exact hmain
  have huv : u ^ m = v ^ m := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, hu, hv]
    rw [← star_pow]
    exact quad_eq_star_of_im_zero (w ^ m) him
  have hresInt : (p : ℤ) ∣ lucasU P Q z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [intCast_lucasU]
    exact hres
  obtain ⟨c, hc⟩ := hresInt
  have himz : (w ^ z).im = (p : R) * (c : R) := by
    rw [← lucasU_eq_im_omega_pow, ← intCast_lucasU, hc]
    push_cast
    rfl
  have hdiff : w ^ z - (star w) ^ z = (p : A) *
      (f (c : R) * (2 * w - f (P : R))) := by
    rw [← star_pow, quad_sub_star, himz]
    change f ((p : R) * (c : R)) * (2 * w - f (P : R)) = _
    rw [map_mul, map_natCast]
    ring
  have hpR : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have hpA : (p : A) ^ 2 = 0 := by
    have hpmap : f (p : R) = (p : A) := map_natCast f p
    calc
      (p : A) ^ 2 = (f (p : R)) ^ 2 := by rw [hpmap]
      _ = f ((p : R) ^ 2) := (f.map_pow _ _).symm
      _ = 0 := by rw [hpR, map_zero]
  have hsq : (w ^ z - (star w) ^ z) ^ 2 = 0 := by
    rw [hdiff, mul_pow, hpA, zero_mul]
  have hann : (p : A) * (w ^ z - (star w) ^ z) = 0 := by
    rw [hdiff, ← mul_assoc, ← pow_two, hpA, zero_mul]
  have hpowers : w ^ (p * z) = (star w) ^ (p * z) := by
    have h := pow_eq_of_square_zero_sub (w ^ z) ((star w) ^ z) p hp.pos hsq hann
    simpa only [← pow_mul, Nat.mul_comm z p] using h
  have hlift : u ^ (p * z) = v ^ (p * z) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using hpowers
  have hfinal := units_pow_eq_of_coprime u v m p z hm huv hlift
  have heq : w ^ z = star (w ^ z) := by
    have h := congrArg (fun a : Aˣ => (a : A)) hfinal
    rw [star_pow]
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using h
  rw [lucasU_eq_im_omega_pow]
  exact quad_im_zero_of_eq_star h2R (w ^ z) heq

/-- A prime square dividing an ordinary Lucas probable prime forces every
residual local Lucas zero to lift, with no bound on n or its other factors. -/
theorem ordinaryLucas_square_lift {n p z : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (P Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : lucasU (P : ZMod n) (Q : ZMod n) (n + 1) = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) z = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hm : (n + 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hlocal := congrArg (ZMod.castHom hdiv (ZMod (p ^ 2))) hmain
  simp only [map_lucasU, map_intCast, map_zero] at hlocal
  exact lucas_square_lift_of_residual_zero hp hp2 P Q hQ hm hlocal hres

/-- The inert discriminant case already gives the required p+1 lift. -/
theorem ordinaryLucas_square_lift_inert {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p + 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 Q hJ
  simpa only [Int.cast_one] using ordinaryLucas_square_lift hp hp2 hdiv 1 Q hQ hm hr

/-- In the split nonzero-discriminant case, Frobenius fixes the quadratic
generator. Its unit norm then forces U_(p-1)=0. -/
theorem prime_lucas_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    lucasU (1 : ZMod p) (Q : ZMod p) (p - 1) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let q : ZMod p := Q
  let A := QuadraticAlgebra (ZMod p) (-q) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  letI : CharP A p := charP_of_injective_algebraMap
    (R := ZMod p) (A := A) QuadraticAlgebra.algebraMap_injective p
  let w : A := omega
  let x : A := 2 * w - 1
  have hw2 : w ^ 2 = w - f q := by
    ext <;> simp [w, f, A, pow_two, algebraMap_eq]
  have hx2 : x ^ 2 = f (1 - 4 * q) := by
    calc
      x ^ 2 = 4 * w ^ 2 - 4 * w + 1 := by dsimp [x]; ring
      _ = f (1 - 4 * q) := by
        rw [hw2]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        ring
  have hEuler : (1 - 4 * q) ^ (p / 2) = 1 := by
    have he := legendreSym.eq_pow p (1 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa [q] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (1 - 4 * q)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((1 - 4 * q) ^ (p / 2)) * x := by rw [map_pow]
      _ = x := by rw [hEuler, map_one, one_mul]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have htwoUnit : IsUnit (2 : A) := by
    have hh := (isUnit_iff_ne_zero.mpr htwo).map f
    simpa only [map_ofNat] using hh
  have htwoP : (2 : A) ^ p = 2 := by
    have hh := congrArg f (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hh
  have hwp : w ^ p = w := by
    apply htwoUnit.mul_left_cancel
    calc
      2 * w ^ p = (2 * w - 1) ^ p + 1 := by
        rw [sub_pow_char, mul_pow, htwoP, one_pow]
        ring
      _ = x + 1 := by rw [show 2 * w - 1 = x from rfl, hxp]
      _ = 2 * w := by dsimp [x]; ring
  have hwU : IsUnit w := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    simpa [w, QuadraticAlgebra.norm_def, omega] using intCast_isUnit_of_coprime Q p hQ
  have hwm1 : w ^ (p - 1) = 1 := by
    apply hwU.mul_right_cancel
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by have := hp.two_le; omega),
      hwp, one_mul]
  rw [lucasU_eq_im_omega_pow]
  change (w ^ (p - 1)).im = 0
  rw [hwm1, QuadraticAlgebra.im_one]

theorem ordinaryLucas_square_lift_split {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p - 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p - 1) = 0 := by
    simpa only [Int.cast_one] using prime_lucas_split hp hp2 Q hQ hJ
  simpa only [Int.cast_one] using ordinaryLucas_square_lift hp hp2 hdiv 1 Q hQ hm hr

/-- The local square obstruction for either split or inert discriminant. -/
theorem ordinaryLucas_square_lift_either {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hD : (1 - 4 * Q).natAbs.Coprime p) (hmain : OrdinaryLucas n 1 (Q : ZMod n)) :
    lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p + 1) = 0 := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
  · exact Or.inl (ordinaryLucas_square_lift_split hp hp2 hdiv Q hQ hmain hplus)
  · exact Or.inr (ordinaryLucas_square_lift_inert hp hp2 hdiv Q hQ hmain hminus)

/-- Exact guarded Selfridge corollary used by finite prime-square certificates. -/
theorem guarded_ordinaryLucas_square_lift_either {n p k : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hdiv : p ^ 2 ∣ n)
    (hg : InputGuards n k) (hmain : OrdinaryLucas n 1 (selfridgeQ k : ZMod n)) :
    lucasU (1 : ZMod (p ^ 2)) (selfridgeQ k : ZMod (p ^ 2)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ 2)) (selfridgeQ k : ZMod (p ^ 2)) (p + 1) = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hQ : (selfridgeQ k).natAbs.Coprime p :=
    (show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn
  have hnz : n ≠ 0 := by have := hg.1; omega
  letI : NeZero n := ⟨hnz⟩
  have hDgcd : (selfridgeD k).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hg.2.2.2.1.1.1] at hz
    norm_num at hz
  have hD : (1 - 4 * selfridgeQ k).natAbs.Coprime p := by
    rw [selfridge_discriminant]
    apply Nat.Coprime.of_dvd_right hpn
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hDgcd
  exact ordinaryLucas_square_lift_either hp hp2 hdiv (selfridgeQ k) hQ hD hmain

#print axioms lucas_square_lift_of_residual_zero
#print axioms ordinaryLucas_square_lift
#print axioms ordinaryLucas_square_lift_inert
#print axioms prime_lucas_split
#print axioms ordinaryLucas_square_lift_either
#print axioms guarded_ordinaryLucas_square_lift_either

end BPSW
