import BPSW.LucasLifting

/-!
Unrestricted prime-power Lucas lifting, by repeatedly applying a square-zero
step from p^e to p^(e+1). This does not postulate a reduction-kernel theorem.
-/

namespace BPSW

open QuadraticAlgebra

/-- A residual zero modulo p^e lifts one level whenever another zero occurs
at an index coprime to p. All integer Lucas parameters P,Q are allowed. -/
theorem lucas_primePower_succ_lift {p m z e : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p) (he : 0 < e)
    (hmain : lucasU (P : ZMod (p ^ (e + 1))) (Q : ZMod (p ^ (e + 1))) m = 0)
    (hres : lucasU (P : ZMod (p ^ e)) (Q : ZMod (p ^ e)) z = 0) :
    lucasU (P : ZMod (p ^ (e + 1))) (Q : ZMod (p ^ (e + 1))) z = 0 := by
  let R := ZMod (p ^ (e + 1))
  let A := QuadraticAlgebra R (-(Q : R)) (P : R)
  let f : R →+* A := algebraMap R A
  let w : A := omega
  have h2R : IsUnit (2 : R) := by
    apply (ZMod.isUnit_iff_coprime 2 (p ^ (e + 1))).mpr
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right (e + 1)
  have hQR : IsUnit (Q : R) :=
    intCast_isUnit_of_coprime Q (p ^ (e + 1)) (hQ.pow_right (e + 1))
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
  have hresInt : ((p ^ e : ℕ) : ℤ) ∣ lucasU P Q z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp
    rw [intCast_lucasU]
    exact hres
  obtain ⟨c, hc⟩ := hresInt
  have himz : (w ^ z).im = (p : R) ^ e * (c : R) := by
    rw [← lucasU_eq_im_omega_pow, ← intCast_lucasU, hc]
    push_cast
    rfl
  have hdiff : w ^ z - (star w) ^ z = (p : A) ^ e *
      (f (c : R) * (2 * w - f (P : R))) := by
    rw [← star_pow, quad_sub_star, himz]
    change f ((p : R) ^ e * (c : R)) * (2 * w - f (P : R)) = _
    rw [map_mul, map_pow, map_natCast]
    ring
  have hpR : (p : R) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have hpA : (p : A) ^ (e + 1) = 0 := by
    have hpmap : f (p : R) = (p : A) := map_natCast f p
    calc
      (p : A) ^ (e + 1) = (f (p : R)) ^ (e + 1) := by rw [hpmap]
      _ = f ((p : R) ^ (e + 1)) := (f.map_pow _ _).symm
      _ = 0 := by rw [hpR, map_zero]
  have hp2e : ((p : A) ^ e) ^ 2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega : e + 1 ≤ e * 2) hpA
  have hsq : (w ^ z - (star w) ^ z) ^ 2 = 0 := by
    rw [hdiff, mul_pow, hp2e, zero_mul]
  have hann : (p : A) * (w ^ z - (star w) ^ z) = 0 := by
    rw [hdiff, ← mul_assoc, ← pow_succ', hpA, zero_mul]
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

/-- An ordinary Lucas zero at a p-coprime index removes every possible
p-power increase in the local Lucas rank, at any prescribed finite depth E. -/
theorem lucas_primePower_lift_of_residual_zero {p m z E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p) (hE : 0 < E)
    (hmain : lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) m = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) z = 0 := by
  have aux : ∀ t : ℕ, 0 < t →
      lucasU (P : ZMod (p ^ t)) (Q : ZMod (p ^ t)) m = 0 →
      lucasU (P : ZMod (p ^ t)) (Q : ZMod (p ^ t)) z = 0 := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
        intro _ht htop
        cases t with
        | zero =>
            have hdiv : p ^ (0 + 1) ∣ p := by simp
            have hbase := congrArg (ZMod.castHom hdiv (ZMod (p ^ (0 + 1)))) hres
            simpa only [map_lucasU, map_intCast, map_zero] using hbase
        | succ e =>
            have hdiv : p ^ (e + 1) ∣ p ^ (e + 1 + 1) := pow_dvd_pow p (by omega)
            have hdown := congrArg (ZMod.castHom hdiv (ZMod (p ^ (e + 1)))) htop
            simp only [map_lucasU, map_intCast, map_zero] at hdown
            exact lucas_primePower_succ_lift hp hp2 P Q hQ hm (by omega) htop
              (ih (by omega) hdown)
  exact aux E hE hmain

/-- Every prime-power divisor of an ordinary Lucas probable prime satisfies
the lifted zero condition at every residual Lucas zero, with no bound on E. -/
theorem ordinaryLucas_primePower_lift {n p z E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (P Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : lucasU (P : ZMod n) (Q : ZMod n) (n + 1) = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) z = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hm : (n + 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hlocal := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hmain
  simp only [map_lucasU, map_intCast, map_zero] at hlocal
  exact lucas_primePower_lift_of_residual_zero hp hp2 P Q hQ hm hE hlocal hres

theorem ordinaryLucas_primePower_lift_inert {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p + 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 Q hJ
  simpa only [Int.cast_one] using ordinaryLucas_primePower_lift hp hp2 hE hdiv 1 Q hQ hm hr

theorem ordinaryLucas_primePower_lift_split {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p - 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p - 1) = 0 := by
    simpa only [Int.cast_one] using prime_lucas_split hp hp2 Q hQ hJ
  simpa only [Int.cast_one] using ordinaryLucas_primePower_lift hp hp2 hE hdiv 1 Q hQ hm hr

theorem ordinaryLucas_primePower_lift_either {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p)
    (hmain : OrdinaryLucas n 1 (Q : ZMod n)) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p + 1) = 0 := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
  · exact Or.inl (ordinaryLucas_primePower_lift_split hp hp2 hE hdiv Q hQ hmain hplus)
  · exact Or.inr (ordinaryLucas_primePower_lift_inert hp hp2 hE hdiv Q hQ hmain hminus)

theorem guarded_ordinaryLucas_primePower_lift_either {n p k E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (hg : InputGuards n k) (hmain : OrdinaryLucas n 1 (selfridgeQ k : ZMod n)) :
    lucasU (1 : ZMod (p ^ E)) (selfridgeQ k : ZMod (p ^ E)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ E)) (selfridgeQ k : ZMod (p ^ E)) (p + 1) = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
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
  exact ordinaryLucas_primePower_lift_either hp hp2 hE hdiv (selfridgeQ k) hQ hD hmain

#print axioms lucas_primePower_succ_lift
#print axioms lucas_primePower_lift_of_residual_zero
#print axioms ordinaryLucas_primePower_lift
#print axioms ordinaryLucas_primePower_lift_inert
#print axioms ordinaryLucas_primePower_lift_split
#print axioms guarded_ordinaryLucas_primePower_lift_either

end BPSW
