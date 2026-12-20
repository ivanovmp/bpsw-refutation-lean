import BPSW.LucasPrimePower

/-!
The Lucas rank is the actual order of omega / star omega in the unit group
of the quadratic algebra. Its zero criterion is proved from the original
recurrence, without rank axioms. A unit discriminant is not needed for the
zero criterion itself; it enters only the prime p-1 / p+1 bounds.
-/

namespace BPSW

open QuadraticAlgebra

theorem lucasOmega_isUnit {R : Type*} [CommRing R] (P Q : R) (hQ : IsUnit Q) :
    IsUnit (omega : QuadraticAlgebra R (-Q) P) := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  simpa [QuadraticAlgebra.norm_def, omega] using hQ

noncomputable def lucasOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : (QuadraticAlgebra R (-Q) P)ˣ :=
  (lucasOmega_isUnit P Q hQ).unit

noncomputable def lucasStarOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : (QuadraticAlgebra R (-Q) P)ˣ :=
  (lucasOmega_isUnit P Q hQ).star.unit

@[simp] theorem coe_lucasOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) :
    (lucasOmegaUnit P Q hQ : QuadraticAlgebra R (-Q) P) = omega :=
  (lucasOmega_isUnit P Q hQ).unit_spec

@[simp] theorem coe_lucasStarOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) :
    (lucasStarOmegaUnit P Q hQ : QuadraticAlgebra R (-Q) P) = star omega :=
  (lucasOmega_isUnit P Q hQ).star.unit_spec

/-- The quotient of the two conjugate roots, in the actual unit group. -/
noncomputable def lucasRatio {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : (QuadraticAlgebra R (-Q) P)ˣ :=
  lucasOmegaUnit P Q hQ / lucasStarOmegaUnit P Q hQ

/-- The rank is a group order, not an assumed period of the sequence. -/
noncomputable def lucasRank {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : ℕ := orderOf (lucasRatio P Q hQ)

theorem lucasU_eq_zero_iff_ratio_pow_eq_one {R : Type*} [CommRing R]
    (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q) (m : ℕ) :
    lucasU P Q m = 0 ↔ lucasRatio P Q hQ ^ m = 1 := by
  rw [lucasRatio, div_pow, div_eq_one]
  constructor
  · intro hm
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, coe_lucasOmegaUnit, coe_lucasStarOmegaUnit]
    rw [← star_pow]
    apply quad_eq_star_of_im_zero
    rw [← lucasU_eq_im_omega_pow]
    exact hm
  · intro hm
    have hv := congrArg (fun u : (QuadraticAlgebra R (-Q) P)ˣ =>
      (u : QuadraticAlgebra R (-Q) P)) hm
    simp only [Units.val_pow_eq_pow_val, coe_lucasOmegaUnit,
      coe_lucasStarOmegaUnit] at hv
    rw [← star_pow] at hv
    rw [lucasU_eq_im_omega_pow]
    exact quad_im_zero_of_eq_star h2 _ hv

theorem lucasU_eq_zero_iff_rank_dvd {R : Type*} [CommRing R]
    (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q) (m : ℕ) :
    lucasU P Q m = 0 ↔ lucasRank P Q hQ ∣ m := by
  rw [lucasRank, orderOf_dvd_iff_pow_eq_one]
  exact lucasU_eq_zero_iff_ratio_pow_eq_one P Q h2 hQ m

theorem lucasU_rank_eq_zero {R : Type*} [CommRing R]
    (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q) :
    lucasU P Q (lucasRank P Q hQ) = 0 :=
  (lucasU_eq_zero_iff_rank_dvd P Q h2 hQ _).mpr dvd_rfl

theorem lucasRank_pos {R : Type*} [CommRing R] [Finite R]
    (P Q : R) (hQ : IsUnit Q) : 0 < lucasRank P Q hQ := by
  let A := QuadraticAlgebra R (-Q) P
  letI : Finite A := Finite.of_injective
    (fun z : A => (z.re, z.im)) (by
      intro z w h
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
  letI : Finite Aˣ := Finite.of_injective (fun u : Aˣ => (u : A))
    (by intro u v h; exact Units.ext h)
  exact orderOf_pos (lucasRatio P Q hQ)

/-- Integer parameters reduced modulo N, with a genuinely defined unit rank. -/
noncomputable def lucasRankMod (P Q : ℤ) (N : ℕ)
    (hQ : Q.natAbs.Coprime N) : ℕ :=
  lucasRank (P : ZMod N) (Q : ZMod N) (intCast_isUnit_of_coprime Q N hQ)

theorem lucasU_mod_eq_zero_iff_rank_dvd (P Q : ℤ) (N : ℕ)
    (h2 : Nat.Coprime 2 N) (hQ : Q.natAbs.Coprime N) (m : ℕ) :
    lucasU (P : ZMod N) (Q : ZMod N) m = 0 ↔ lucasRankMod P Q N hQ ∣ m :=
  lucasU_eq_zero_iff_rank_dvd (P : ZMod N) (Q : ZMod N)
    ((ZMod.isUnit_iff_coprime 2 N).mpr h2) (intCast_isUnit_of_coprime Q N hQ) m

theorem lucasU_rankMod_eq_zero (P Q : ℤ) (N : ℕ)
    (h2 : Nat.Coprime 2 N) (hQ : Q.natAbs.Coprime N) :
    lucasU (P : ZMod N) (Q : ZMod N) (lucasRankMod P Q N hQ) = 0 :=
  (lucasU_mod_eq_zero_iff_rank_dvd P Q N h2 hQ _).mpr dvd_rfl

theorem lucasRankMod_pos (P Q : ℤ) (N : ℕ) (hN : N ≠ 0)
    (hQ : Q.natAbs.Coprime N) : 0 < lucasRankMod P Q N hQ := by
  letI : NeZero N := ⟨hN⟩
  exact lucasRank_pos _ _ _

/-- Reducing the modulus cannot increase the rank; this follows by reducing
the actual recurrence zero at the upstairs rank. -/
theorem lucasRankMod_dvd_of_dvd_modulus (P Q : ℤ) {N M : ℕ}
    (hNM : N ∣ M) (h2 : Nat.Coprime 2 M) (hQ : Q.natAbs.Coprime M) :
    lucasRankMod P Q N (hQ.of_dvd_right hNM) ∣ lucasRankMod P Q M hQ := by
  have hz := lucasU_rankMod_eq_zero P Q M h2 hQ
  have hd := congrArg (ZMod.castHom hNM (ZMod N)) hz
  simp only [map_lucasU, map_intCast, map_zero] at hd
  exact (lucasU_mod_eq_zero_iff_rank_dvd P Q N (h2.of_dvd_right hNM)
    (hQ.of_dvd_right hNM) _).mp hd

/-- Exact rank stability at every prime-power depth, forced by a Lucas zero
at an index coprime to p. No discriminant assumption is required here. -/
theorem lucasRankMod_primePower_eq_of_zero {p m E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p) (hE : 0 < E)
    (hmain : lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) m = 0) :
    lucasRankMod P Q (p ^ E) (hQ.pow_right E) = lucasRankMod P Q p hQ := by
  have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
  apply Nat.dvd_antisymm
  · apply (lucasU_mod_eq_zero_iff_rank_dvd P Q (p ^ E)
      (h2.pow_right E) (hQ.pow_right E) _).mp
    exact lucas_primePower_lift_of_residual_zero hp hp2 P Q hQ hm hE hmain
      (lucasU_rankMod_eq_zero P Q p h2 hQ)
  · exact lucasRankMod_dvd_of_dvd_modulus P Q (dvd_pow_self p hE.ne')
      (h2.pow_right E) (hQ.pow_right E)

/-- Every ordinary Lucas pass has unchanged local rank at every prime-power
divisor of its input, including all multiplicities of the other primes. -/
theorem ordinaryLucas_rank_primePower_eq {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (P Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : lucasU (P : ZMod n) (Q : ZMod n) (n + 1) = 0) :
    lucasRankMod P Q (p ^ E) (hQ.pow_right E) = lucasRankMod P Q p hQ := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hm : (n + 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hlocal := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hmain
  simp only [map_lucasU, map_intCast, map_zero] at hlocal
  exact lucasRankMod_primePower_eq_of_zero hp hp2 P Q hQ hm hE hlocal

#print axioms lucasU_eq_zero_iff_ratio_pow_eq_one
#print axioms lucasU_eq_zero_iff_rank_dvd
#print axioms lucasRankMod_pos
#print axioms lucasRankMod_primePower_eq_of_zero
#print axioms ordinaryLucas_rank_primePower_eq

end BPSW
