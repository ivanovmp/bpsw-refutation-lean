import BPSW.WeakLocalCriterion

/-!
Strong Lucas conditions retain the actual scalar -1. No uniqueness of
involutions is assumed in the full quadratic-algebra unit group. The only
uniqueness used below is proved for powers of one fixed element.
-/

namespace BPSW

open QuadraticAlgebra

theorem lucasV_eq_trace_omega_pow {R : Type*} [CommRing R] (P Q : R) (m : ℕ) :
    lucasV P Q m = 2 * ((omega : QuadraticAlgebra R (-Q) P) ^ m).re +
      P * ((omega : QuadraticAlgebra R (-Q) P) ^ m).im := by
  cases m with
  | zero => simp
  | succ k =>
      rw [(lucas_omega_pow_components P Q k).1, (lucas_omega_pow_components P Q k).2,
        lucasV_eq, lucasU_step]
      ring

theorem omega_pow_add_star_eq_lucasV {R : Type*} [CommRing R] (P Q : R) (m : ℕ) :
    (omega : QuadraticAlgebra R (-Q) P) ^ m + star (omega ^ m) =
      algebraMap R _ (lucasV P Q m) := by
  ext
  · simp only [re_add, re_star, algebraMap_eq]
    rw [lucasV_eq_trace_omega_pow]
    ring
  · simp only [im_add, im_star, algebraMap_eq, add_neg_cancel]

/-- The exact V bridge only requires Q to be a unit. The value on the right
is the scalar -1 unit, rather than an unspecified involution. -/
theorem lucasV_eq_zero_iff_ratio_pow_eq_neg_one {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) (m : ℕ) :
    lucasV P Q m = 0 ↔ lucasRatio P Q hQ ^ m = -1 := by
  rw [lucasRatio, div_pow, div_eq_iff_eq_mul, neg_one_mul]
  constructor
  · intro hm
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg,
      coe_lucasOmegaUnit, coe_lucasStarOmegaUnit]
    rw [← star_pow]
    apply eq_neg_iff_add_eq_zero.mpr
    rw [omega_pow_add_star_eq_lucasV, hm, map_zero]
  · intro hm
    have hv := congrArg (fun u : (QuadraticAlgebra R (-Q) P)ˣ =>
      (u : QuadraticAlgebra R (-Q) P)) hm
    simp only [Units.val_pow_eq_pow_val, Units.val_neg,
      coe_lucasOmegaUnit, coe_lucasStarOmegaUnit] at hv
    rw [← star_pow] at hv
    have hsum := eq_neg_iff_add_eq_zero.mp hv
    rw [omega_pow_add_star_eq_lucasV] at hsum
    apply QuadraticAlgebra.algebraMap_injective
    simpa only [map_zero] using hsum

theorem map_lucasV {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P Q : R) (m : ℕ) : f (lucasV P Q m) = lucasV (f P) (f Q) m := by
  simp only [lucasV_eq, map_sub, map_mul, map_ofNat, map_lucasU]

theorem intCast_lucasV (P Q : ℤ) (N m : ℕ) :
    ((lucasV P Q m : ℤ) : ZMod N) = lucasV (P : ZMod N) (Q : ZMod N) m :=
  map_lucasV (Int.castRingHom (ZMod N)) P Q m

/-- Any two nonidentity involutions among powers of a fixed element coincide.
This does not assert uniqueness of involutions in the ambient monoid. -/
theorem pow_involution_unique {G : Type*} [Monoid G] (g : G) (a b : ℕ)
    (ha2 : (g ^ a) ^ 2 = 1) (ha1 : g ^ a ≠ 1)
    (hb2 : (g ^ b) ^ 2 = 1) (hb1 : g ^ b ≠ 1) : g ^ a = g ^ b := by
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    exact ha1 (by simp [this])
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨a * 2, by omega, by simpa only [pow_mul] using ha2⟩
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have half : ∀ k : ℕ, (g ^ k) ^ 2 = 1 → g ^ k ≠ 1 →
      2 * (k % orderOf g) = orderOf g := by
    intro k hk2 hk1
    have hrlt : k % orderOf g < orderOf g := Nat.mod_lt k hpos
    have hrpos : 0 < k % orderOf g := by
      by_contra hbad
      have hrzero : k % orderOf g = 0 := by omega
      have hp := pow_mod_orderOf g k
      rw [hrzero, pow_zero] at hp
      exact hk1 hp.symm
    have hdiv : orderOf g ∣ 2 * (k % orderOf g) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm 2, pow_mul, pow_mod_orderOf]
      exact hk2
    obtain ⟨c, hc⟩ := hdiv
    have hcpos : 0 < c := by nlinarith
    have hclt : c < 2 := by nlinarith
    have hc1 : c = 1 := by omega
    simpa only [hc1, mul_one] using hc
  have hab : a % orderOf g = b % orderOf g := by
    have hh₁ := half a ha2 ha1
    have hh₂ := half b hb2 hb1
    omega
  rw [← pow_mod_orderOf g a, ← pow_mod_orderOf g b, hab]

/-- An already observed nonidentity involution in the cyclic powers is the
one reached by the usual strong chain at every annihilating target index. -/
theorem strong_power_of_involution_in_powers {G : Type*} [Monoid G]
    (g ε : G) (hε2 : ε ^ 2 = 1) (hε1 : ε ≠ 1) (hε : ∃ k : ℕ, g ^ k = ε)
    (s d : ℕ) (h : g ^ (2 ^ s * d) = 1) :
    g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = ε := by
  obtain ⟨k, hk⟩ := hε
  induction s with
  | zero => exact Or.inl (by simpa only [pow_zero, one_mul] using h)
  | succ s ih =>
      have hsq : (g ^ (2 ^ s * d)) ^ 2 = 1 := by
        rw [← pow_mul, show 2 ^ s * d * 2 = 2 ^ (s + 1) * d by
          rw [pow_succ]; ring]
        exact h
      by_cases hprev : g ^ (2 ^ s * d) = 1
      · rcases ih hprev with hd | ⟨r, hrs, hr⟩
        · exact Or.inl hd
        · exact Or.inr ⟨r, by omega, hr⟩
      · refine Or.inr ⟨s, by omega, ?_⟩
        have hh := pow_involution_unique g (2 ^ s * d) k hsq hprev
          (by rw [hk]; exact hε2) (by rw [hk]; exact hε1)
        exact hh.trans hk

theorem strong_power_transfer {G : Type*} [Monoid G] (g ε : G)
    (hε2 : ε ^ 2 = 1) (hε1 : ε ≠ 1) (s d t e : ℕ) (hd : Odd d)
    (hold : g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = ε)
    (hnew : g ^ (2 ^ t * e) = 1) :
    g ^ e = 1 ∨ ∃ r : ℕ, r < t ∧ g ^ (2 ^ r * e) = ε := by
  rcases hold with hodd | ⟨r, _hrs, hr⟩
  · left
    have hod : orderOf g ∣ d := orderOf_dvd_of_pow_eq_one hodd
    have ho2 : (orderOf g).Coprime 2 := (Nat.coprime_two_right.mpr hd).of_dvd_left hod
    have hot : orderOf g ∣ 2 ^ t * e := orderOf_dvd_of_pow_eq_one hnew
    exact orderOf_dvd_iff_pow_eq_one.mp ((ho2.pow_right t).dvd_mul_left.mp hot)
  · exact strong_power_of_involution_in_powers g ε hε2 hε1 ⟨_, hr⟩ t e hnew

theorem strongLucas_iff_ratio_strong {n : ℕ} (P Q : ZMod n)
    (h2 : IsUnit (2 : ZMod n)) (hQ : IsUnit Q) :
    StrongLucas n P Q ↔ ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
      (lucasRatio P Q hQ ^ e = 1 ∨ ∃ r : ℕ,
        r < t ∧ lucasRatio P Q hQ ^ (2 ^ r * e) = -1) := by
  unfold StrongLucas
  simp_rw [lucasU_eq_zero_iff_ratio_pow_eq_one P Q h2 hQ,
    lucasV_eq_zero_iff_ratio_pow_eq_neg_one P Q hQ]

/-- A strong Lucas pass descends to an odd divisor whenever the ordinary
Lucas congruence holds at that divisor's own index. Parameters stay fixed;
this does not assume that a Selfridge selector chooses them again. -/
theorem strongLucas_descends_of_ordinary {m n : ℕ}
    (hm : 1 < m) (hom : Odd m) (hmn : m ∣ n) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime m)
    (hold : StrongLucas n (P : ZMod n) (Q : ZMod n))
    (hnew : OrdinaryLucas m (P : ZMod m) (Q : ZMod m)) :
    StrongLucas m (P : ZMod m) (Q : ZMod m) := by
  let R := ZMod m
  let A := QuadraticAlgebra R (-(Q : R)) (P : R)
  have hQR : IsUnit (Q : R) := intCast_isUnit_of_coprime Q m hQ
  have h2R : IsUnit (2 : R) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hom)
  let g : Aˣ := lucasRatio (P : R) (Q : R) hQR
  have hm2 : 2 < m := by obtain ⟨a, ha⟩ := hom; omega
  letI : Fact (2 < m) := ⟨hm2⟩
  have hminus : (-1 : Aˣ) ≠ 1 := by
    intro heq
    have hre := congrArg (fun u : Aˣ => (u : A).re) heq
    change (-1 : ZMod m) = 1 at hre
    exact ZMod.neg_one_ne_one hre
  obtain ⟨s, d, _hnd, hd, hbranch⟩ := hold
  have holdg : g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = -1 := by
    rcases hbranch with hU | ⟨r, hrs, hV⟩
    · left
      have hdown := congrArg (ZMod.castHom hmn (ZMod m)) hU
      simp only [map_lucasU, map_intCast, map_zero] at hdown
      exact (lucasU_eq_zero_iff_ratio_pow_eq_one (P : R) (Q : R) h2R hQR d).mp hdown
    · right
      have hdown := congrArg (ZMod.castHom hmn (ZMod m)) hV
      simp only [map_lucasV, map_intCast, map_zero] at hdown
      exact ⟨r, hrs,
        (lucasV_eq_zero_iff_ratio_pow_eq_neg_one (P : R) (Q : R) hQR _).mp hdown⟩
  obtain ⟨t, e, he, hme⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m + 1 ≠ 0)
  have hnewg : g ^ (2 ^ t * e) = 1 := by
    rw [← hme]
    exact (lucasU_eq_zero_iff_ratio_pow_eq_one (P : R) (Q : R) h2R hQR _).mp hnew
  have hminus2 : (-1 : Aˣ) ^ 2 = 1 := by rw [pow_two, neg_mul_neg, one_mul]
  have hh := strong_power_transfer g (-1) hminus2 hminus s d t e hd holdg hnewg
  apply (strongLucas_iff_ratio_strong (P : ZMod m) (Q : ZMod m) h2R hQR).mpr
  exact ⟨t, e, hme, he, hh⟩

noncomputable def lucasRatioMod (P Q : ℤ) (N : ℕ)
    (hQ : Q.natAbs.Coprime N) :
    (QuadraticAlgebra (ZMod N) (-(Q : ZMod N)) (P : ZMod N))ˣ :=
  lucasRatio (P : ZMod N) (Q : ZMod N) (intCast_isUnit_of_coprime Q N hQ)

theorem lucasU_mod_zero_iff_local_ratio (P Q : ℤ) (n : ℕ)
    (ho : Odd n) (hQ : Q.natAbs.Coprime n) (m : ℕ) :
    lucasU (P : ZMod n) (Q : ZMod n) m = 0 ↔
      ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
        lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ m = 1 := by
  have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
  constructor
  · intro hz p E _hp _hE hdiv
    have hd := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hz
    simp only [map_lucasU, map_intCast, map_zero] at hd
    exact (lucasU_eq_zero_iff_ratio_pow_eq_one _ _
      ((ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr (h2.of_dvd_right hdiv))
      (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mp hd
  · intro hlocal
    have hz : ((lucasU P Q m : ℤ) : ZMod n) = 0 := by
      apply intCast_eq_zero_of_primePower
      intro p E hp hE hdiv
      rw [intCast_lucasU]
      exact (lucasU_eq_zero_iff_ratio_pow_eq_one _ _
        ((ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr (h2.of_dvd_right hdiv))
        (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mpr
        (hlocal p E hp hE hdiv)
    rwa [intCast_lucasU] at hz

theorem lucasV_mod_zero_iff_local_ratio (P Q : ℤ) (n : ℕ)
    (hQ : Q.natAbs.Coprime n) (m : ℕ) :
    lucasV (P : ZMod n) (Q : ZMod n) m = 0 ↔
      ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
        lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ m = -1 := by
  constructor
  · intro hz p E _hp _hE hdiv
    have hd := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hz
    simp only [map_lucasV, map_intCast, map_zero] at hd
    exact (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _
      (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mp hd
  · intro hlocal
    have hz : ((lucasV P Q m : ℤ) : ZMod n) = 0 := by
      apply intCast_eq_zero_of_primePower
      intro p E hp hE hdiv
      rw [intCast_lucasV]
      exact (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _
        (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mpr
        (hlocal p E hp hE hdiv)
    rwa [intCast_lucasV] at hz

/-- Exact synchronization of the same branch at every prime-power divisor.
The negative branch explicitly requires the scalar -1, retaining information
which cannot be dropped for an arbitrary ambient unit group. -/
def StrongLucasLocalConditions (n : ℕ) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime n) : Prop :=
  ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
    ((∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
      lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ e = 1) ∨
    ∃ r : ℕ, r < t ∧
      ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
        lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ (2 ^ r * e) = -1)

theorem strongLucas_iff_local_common_stage (n : ℕ) (P Q : ℤ)
    (ho : Odd n) (hQ : Q.natAbs.Coprime n) :
    StrongLucas n (P : ZMod n) (Q : ZMod n) ↔ StrongLucasLocalConditions n P Q hQ := by
  unfold StrongLucas StrongLucasLocalConditions
  simp_rw [lucasU_mod_zero_iff_local_ratio P Q n ho hQ,
    lucasV_mod_zero_iff_local_ratio P Q n hQ]

#print axioms lucasV_eq_zero_iff_ratio_pow_eq_neg_one
#print axioms pow_involution_unique
#print axioms strong_power_transfer
#print axioms strongLucas_iff_ratio_strong
#print axioms strongLucas_descends_of_ordinary
#print axioms lucasU_mod_zero_iff_local_ratio
#print axioms lucasV_mod_zero_iff_local_ratio
#print axioms strongLucas_iff_local_common_stage

end BPSW
