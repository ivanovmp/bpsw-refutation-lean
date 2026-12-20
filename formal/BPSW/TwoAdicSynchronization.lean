import BPSW.PrimePowerStrong
import Mathlib.Data.Nat.Factorization.Basic

/-!
An order formulation of synchronization in the strong tests. The local
negative sign is obtained from the proved involution dichotomy; it is not
inferred from even order in an arbitrary ambient group.
-/

namespace BPSW

theorem power_eq_involution_iff_orderOf {G : Type*} [Monoid G]
    (g ε : G) (hε : ε ≠ 1) (hεsq : ε ^ 2 = 1)
    (hdich : ∀ k : ℕ, (g ^ k) ^ 2 = 1 → g ^ k = 1 ∨ g ^ k = ε)
    (r : ℕ) : g ^ (2 ^ r) = ε ↔ orderOf g = 2 ^ (r + 1) := by
  constructor
  · intro h
    apply orderOf_eq_prime_pow (p := 2)
    · rwa [h]
    · rw [pow_succ, pow_mul, h, hεsq]
  · intro h
    have hsq : (g ^ (2 ^ r)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← h, pow_orderOf_eq_one]
    rcases hdich (2 ^ r) hsq with hone | hneg
    · have hdiv := orderOf_dvd_of_pow_eq_one hone
      rw [h] at hdiv
      have hle : 2 ^ (r + 1) ≤ 2 ^ r := Nat.le_of_dvd (by positivity) hdiv
      have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · exact hneg

theorem orderOf_odd_power_twoPart {G : Type*} [Monoid G]
    (g : G) {t d : ℕ} (hd : Odd d) (hpow : g ^ (2 ^ t * d) = 1) :
    orderOf (g ^ d) = 2 ^ ((orderOf g).factorization 2) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hd)
  have hgd : (g ^ d) ^ (2 ^ t) = 1 := by
    rw [← pow_mul, Nat.mul_comm]
    exact hpow
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hgd)
  have hgcdodd : ¬ 2 ∣ Nat.gcd (orderOf g) d := by
    intro hh
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr
      (hh.trans (Nat.gcd_dvd_right _ _)))
  have hval : (orderOf (g ^ d)).factorization 2 = (orderOf g).factorization 2 := by
    rw [orderOf_pow' g hdpos.ne', Nat.factorization_div (Nat.gcd_dvd_left _ _)]
    simp [Nat.factorization_eq_zero_of_not_dvd hgcdodd]
  rw [hv, Nat.factorization_pow_self Nat.prime_two] at hval
  rw [hv, hval]

theorem primePower_ratio_power_eq_neg_one_iff_order {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (P Q : ZMod (p ^ E)) (hQ : IsUnit Q) (d r : ℕ) :
    lucasRatio P Q hQ ^ (2 ^ r * d) = -1 ↔
      orderOf (lucasRatio P Q hQ ^ d) = 2 ^ (r + 1) := by
  let A := QuadraticAlgebra (ZMod (p ^ E)) (-Q) P
  let g : Aˣ := lucasRatio P Q hQ
  have hn : 1 < p ^ E := one_lt_pow₀ hp.one_lt hE.ne'
  letI : NeZero (p ^ E) := ⟨by omega⟩
  letI : Fact (1 < p ^ E) := ⟨hn⟩
  have hε : (-1 : Aˣ) ≠ 1 := by
    intro h
    have hs := congrArg (fun u : Aˣ => (u : A).re) h
    change (-(1 : QuadraticAlgebra (ZMod (p ^ E)) (-Q) P)).re =
      (1 : QuadraticAlgebra (ZMod (p ^ E)) (-Q) P).re at hs
    have htwo : (2 : ZMod (p ^ E)) = 0 := by
      have hsign : (-1 : ZMod (p ^ E)) = 1 := by
        simpa only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] using hs
      linear_combination -hsign
    have hu : IsUnit (2 : ZMod (p ^ E)) := (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    exact hu.ne_zero htwo
  have hdich : ∀ k : ℕ, ((g ^ d) ^ k) ^ 2 = 1 →
      (g ^ d) ^ k = 1 ∨ (g ^ d) ^ k = -1 := by
    intro k hk
    have hsq : (((g ^ d) ^ k : Aˣ) : A) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : Aˣ => (u : A)) hk
    have hnorm : QuadraticAlgebra.norm (((g ^ d) ^ k : Aˣ) : A) = 1 := by
      simp only [Units.val_pow_eq_pow_val, map_pow]
      rw [show QuadraticAlgebra.norm (g : A) = 1 from lucasRatio_norm P Q hQ,
        one_pow, one_pow]
    rcases primePower_norm_one_sq_eq_one hp hp2 hE _ hnorm hsq with hpos | hneg
    · exact Or.inl (Units.ext (by simpa only [Units.val_one] using hpos))
    · exact Or.inr (Units.ext (by simpa only [Units.coe_neg_one] using hneg))
  have hsignsq : (-1 : Aˣ) ^ 2 = 1 := by
    apply Units.ext
    change (-1 : QuadraticAlgebra (ZMod (p ^ E)) (-Q) P) ^ 2 = 1
    ring
  have hh := power_eq_involution_iff_orderOf (g ^ d) (-1) hε hsignsq hdich r
  rw [← pow_mul, Nat.mul_comm d (2 ^ r)] at hh
  exact hh

theorem ordinaryLucas_local_twoPart {n p E t d : ℕ}
    (P Q : ℤ) (ho : Odd n) (hQ : Q.natAbs.Coprime n)
    (hL : OrdinaryLucas n (P : ZMod n) (Q : ZMod n))
    (hnd : n + 1 = 2 ^ t * d) (hd : Odd d)
    (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
    orderOf (lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ d) =
      2 ^ ((lucasRankMod P Q (p ^ E) (hQ.of_dvd_right hdiv)).factorization 2) := by
  apply orderOf_odd_power_twoPart _ hd
  rw [← hnd]
  exact (lucasU_mod_zero_iff_local_ratio P Q n ho hQ (n + 1)).mp hL p E hp hE hdiv

/-- One shared valuation for every prime-power divisor, including repeated
factors. The ranks are the actual orders of the quadratic unit quotient. -/
def LucasTwoAdicConditions (n : ℕ) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) : Prop :=
  ∃ v : ℕ, ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
    (lucasRankMod P Q (p ^ E) (hQ.of_dvd_right hdiv)).factorization 2 = v

theorem strongLucas_iff_ordinary_and_twoAdic {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) :
    StrongLucas n (P : ZMod n) (Q : ZMod n) ↔
      OrdinaryLucas n (P : ZMod n) (Q : ZMod n) ∧ LucasTwoAdicConditions n P Q hQ := by
  have hoddprime : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → p ≠ 2 := by
    intro p E _ hE hdiv hp2
    have hd : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    rw [hp2] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  constructor
  · intro hS
    have hL := strongLucas_implies_ordinaryLucas hS
    refine ⟨hL, ?_⟩
    obtain ⟨t, d, hnd, hd, hstage⟩ :=
      (strongLucas_iff_local_common_stage n P Q ho hQ).mp hS
    rcases hstage with hbase | ⟨r, _hrt, hneg⟩
    · refine ⟨0, ?_⟩
      intro p E hp hE hdiv
      have hh := ordinaryLucas_local_twoPart P Q ho hQ hL hnd hd hp hE hdiv
      rw [hbase p E hp hE hdiv, orderOf_one] at hh
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa using hh.symm
    · refine ⟨r + 1, ?_⟩
      intro p E hp hE hdiv
      have hh := (primePower_ratio_power_eq_neg_one_iff_order hp
        (hoddprime p E hp hE hdiv) hE (P : ZMod (p ^ E)) (Q : ZMod (p ^ E))
        (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) d r).mp
        (hneg p E hp hE hdiv)
      change orderOf (lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ d) = _ at hh
      rw [ordinaryLucas_local_twoPart P Q ho hQ hL hnd hd hp hE hdiv] at hh
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hh
  · rintro ⟨hL, v, hv⟩
    obtain ⟨t, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n + 1 ≠ 0)
    apply (strongLucas_iff_local_common_stage n P Q ho hQ).mpr
    refine ⟨t, d, hnd, hd, ?_⟩
    have hord : ∀ (p E : ℕ) (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n),
        orderOf (lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ d) = 2 ^ v := by
      intro p E hp hE hdiv
      rw [ordinaryLucas_local_twoPart P Q ho hQ hL hnd hd hp hE hdiv, hv p E hp hE hdiv]
    cases v with
    | zero =>
        left
        intro p E hp hE hdiv
        apply orderOf_eq_one_iff.mp
        simpa only [pow_zero] using hord p E hp hE hdiv
    | succ r =>
        right
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        have hdiv : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
        have hlocal := (lucasU_mod_zero_iff_local_ratio P Q n ho hQ (n + 1)).mp
          hL p 1 hp (by omega) hdiv
        rw [hnd] at hlocal
        have hpower : (lucasRatioMod P Q (p ^ 1) (hQ.of_dvd_right hdiv) ^ d) ^ (2 ^ t) = 1 := by
          rw [← pow_mul, Nat.mul_comm]
          exact hlocal
        have horderdiv := orderOf_dvd_of_pow_eq_one hpower
        rw [hord p 1 hp (by omega) hdiv] at horderdiv
        have hle : 2 ^ (r + 1) ≤ 2 ^ t := Nat.le_of_dvd (by positivity) horderdiv
        have hrt : r < t := by
          have hst := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
          omega
        refine ⟨r, hrt, ?_⟩
        intro q E hq hE hqdiv
        apply (primePower_ratio_power_eq_neg_one_iff_order hq
          (hoddprime q E hq hE hqdiv) hE (P : ZMod (q ^ E)) (Q : ZMod (q ^ E))
          (intCast_isUnit_of_coprime Q (q ^ E) (hQ.of_dvd_right hqdiv)) d r).mpr
        exact hord q E hq hE hqdiv

theorem intPower_eq_iff_primePower_local (b c : ℤ) (n m : ℕ) :
    (b : ZMod n) ^ m = (c : ZMod n) ↔
      ∀ (p E : ℕ), Nat.Prime p → 0 < E → p ^ E ∣ n →
        (b : ZMod (p ^ E)) ^ m = (c : ZMod (p ^ E)) := by
  constructor
  · intro h p E _hp _hE hdiv
    simpa only [map_pow, map_intCast] using congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) h
  · intro h
    have hz : ((b ^ m - c : ℤ) : ZMod n) = 0 := by
      apply intCast_eq_zero_of_primePower
      intro p E hp hE hdiv
      simpa only [Int.cast_sub, Int.cast_pow, sub_eq_zero] using h p E hp hE hdiv
    simpa only [Int.cast_sub, Int.cast_pow, sub_eq_zero] using hz

theorem primePower_scalar_power_eq_neg_one_iff_order {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (b : ZMod (p ^ E)) (d r : ℕ) :
    b ^ (2 ^ r * d) = -1 ↔ orderOf (b ^ d) = 2 ^ (r + 1) := by
  letI : Fact (1 < p ^ E) := ⟨one_lt_pow₀ hp.one_lt hE.ne'⟩
  have hε : (-1 : ZMod (p ^ E)) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod (p ^ E)) = 0 := by linear_combination -h
    have hu : IsUnit (2 : ZMod (p ^ E)) := (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    exact hu.ne_zero htwo
  have hh := power_eq_involution_iff_orderOf (b ^ d) (-1) hε (by ring)
    (fun k hk => (primePower_sq_eq_one_iff hp hp2 hE ((b ^ d) ^ k)).mp hk) r
  rwa [← pow_mul, Nat.mul_comm d (2 ^ r)] at hh

def BaseTwoAdicConditions (n : ℕ) : Prop :=
  ∃ v : ℕ, ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
    (orderOf (2 : ZMod (p ^ E))).factorization 2 = v

theorem strongMR2_iff_fermat2_and_twoAdic {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    StrongMR2 n ↔ Fermat2 n ∧ BaseTwoAdicConditions n := by
  have hone (m : ℕ) : (2 : ZMod n) ^ m = 1 ↔
      ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → (2 : ZMod (p ^ E)) ^ m = 1 := by
    simpa only [Int.cast_ofNat, Int.cast_one] using intPower_eq_iff_primePower_local 2 1 n m
  have hneg (m : ℕ) : (2 : ZMod n) ^ m = -1 ↔
      ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → (2 : ZMod (p ^ E)) ^ m = -1 := by
    simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] using intPower_eq_iff_primePower_local 2 (-1) n m
  have hoddprime : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → p ≠ 2 := by
    intro p E _ hE hdiv hp2
    have hd : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    rw [hp2] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hlocal (hF : Fermat2 n) {s d : ℕ} (hnd : n - 1 = 2 ^ s * d) (hd : Odd d)
      {p E : ℕ} (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
      orderOf ((2 : ZMod (p ^ E)) ^ d) =
        2 ^ ((orderOf (2 : ZMod (p ^ E))).factorization 2) := by
    apply orderOf_odd_power_twoPart _ hd
    rw [← hnd]
    exact (hone (n - 1)).mp hF p E hp hE hdiv
  constructor
  · intro hS
    have hF := strongMR2_implies_fermat2 hS
    refine ⟨hF, ?_⟩
    obtain ⟨s, d, hnd, hd, hstage⟩ := hS
    rcases hstage with hbase | ⟨r, _hrs, hr⟩
    · refine ⟨0, ?_⟩
      intro p E hp hE hdiv
      have hh := hlocal hF hnd hd hp hE hdiv
      rw [(hone d).mp hbase p E hp hE hdiv, orderOf_one] at hh
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa using hh.symm
    · refine ⟨r + 1, ?_⟩
      intro p E hp hE hdiv
      have hh := (primePower_scalar_power_eq_neg_one_iff_order hp
        (hoddprime p E hp hE hdiv) hE (2 : ZMod (p ^ E)) d r).mp
        ((hneg (2 ^ r * d)).mp hr p E hp hE hdiv)
      rw [hlocal hF hnd hd hp hE hdiv] at hh
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hh
  · rintro ⟨hF, v, hv⟩
    obtain ⟨s, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n - 1 ≠ 0)
    refine ⟨s, d, hnd, hd, ?_⟩
    have hord : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
        orderOf ((2 : ZMod (p ^ E)) ^ d) = 2 ^ v := by
      intro p E hp hE hdiv
      rw [hlocal hF hnd hd hp hE hdiv, hv p E hp hE hdiv]
    cases v with
    | zero =>
        left
        apply (hone d).mpr
        intro p E hp hE hdiv
        apply orderOf_eq_one_iff.mp
        simpa only [pow_zero] using hord p E hp hE hdiv
    | succ r =>
        right
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        have hdiv : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
        have hpow := (hone (n - 1)).mp hF p 1 hp (by omega) hdiv
        rw [hnd] at hpow
        have hpower : ((2 : ZMod (p ^ 1)) ^ d) ^ (2 ^ s) = 1 := by
          rw [← pow_mul, Nat.mul_comm]
          exact hpow
        have horderdiv := orderOf_dvd_of_pow_eq_one hpower
        rw [hord p 1 hp (by omega) hdiv] at horderdiv
        have hle : 2 ^ (r + 1) ≤ 2 ^ s := Nat.le_of_dvd (by positivity) horderdiv
        have hrs : r < s := by
          have hst := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
          omega
        refine ⟨r, hrs, (hneg (2 ^ r * d)).mpr ?_⟩
        intro q E hq hE hqdiv
        apply (primePower_scalar_power_eq_neg_one_iff_order hq
          (hoddprime q E hq hE hqdiv) hE (2 : ZMod (q ^ E)) d r).mpr
        exact hord q E hq hE hqdiv

def BasePrimeTwoAdicConditions (n : ℕ) : Prop :=
  ∃ v : ℕ, ∀ p : ℕ, Nat.Prime p → p ∣ n →
    (orderOf (2 : ZMod p)).factorization 2 = v

def LucasPrimeTwoAdicConditions (n : ℕ) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) : Prop :=
  ∃ v : ℕ, ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
    (lucasRankMod P Q p (hQ.of_dvd_right hdiv)).factorization 2 = v

theorem fermat2_order_primePower_eq {n p E : ℕ}
    (hn : 1 < n) (ho : Odd n) (hp : Nat.Prime p) (hE : 0 < E)
    (hdiv : p ^ E ∣ n) (hF : Fermat2 n) :
    orderOf (2 : ZMod (p ^ E)) = orderOf (2 : ZMod p) := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have h2 : Nat.Coprime 2 p := (Nat.coprime_two_left.mpr ho).of_dvd_right hpn
  have hlift := ProofBranch.fermat2_primePower_lift hn hp hE hdiv hF
  simpa only [Int.cast_ofNat] using
    baseOrder_primePower_eq_of_fermat_lift hp 2 h2 hE
      (by simpa only [Int.cast_ofNat] using hlift)

theorem baseTwoAdic_iff_prime_of_fermat2 {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (hF : Fermat2 n) :
    BaseTwoAdicConditions n ↔ BasePrimeTwoAdicConditions n := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p hp hpn
    have hd : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
    have hh := hv p 1 hp (by omega) hd
    have heq := congrArg (fun N : ℕ => (orderOf (2 : ZMod N)).factorization 2) (pow_one p)
    exact heq.symm.trans hh
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p E hp hE hdiv
    rw [fermat2_order_primePower_eq hn ho hp hE hdiv hF]
    exact hv p hp ((dvd_pow_self p hE.ne').trans hdiv)

theorem lucasTwoAdic_iff_prime_of_ordinary {n : ℕ}
    (ho : Odd n) (P Q : ℤ) (hQ : Q.natAbs.Coprime n)
    (hL : OrdinaryLucas n (P : ZMod n) (Q : ZMod n)) :
    LucasTwoAdicConditions n P Q hQ ↔ LucasPrimeTwoAdicConditions n P Q hQ := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p hp hpn
    have hd : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
    simpa only [pow_one] using hv p 1 hp (by omega) hd
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p E hp hE hdiv
    have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    have hp2 : p ≠ 2 := by
      intro hh
      rw [hh] at hpn
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpn)
    have hh := ordinaryLucas_rank_primePower_eq hp hp2 hE hdiv P Q
      (hQ.of_dvd_right hpn) hL
    rw [show lucasRankMod P Q (p ^ E) (hQ.of_dvd_right hdiv) =
      lucasRankMod P Q p (hQ.of_dvd_right hpn) from hh]
    exact hv p hp hpn

theorem strongMR2_iff_fermat2_and_prime_twoAdic {n : ℕ}
    (hn : 1 < n) (ho : Odd n) :
    StrongMR2 n ↔ Fermat2 n ∧ BasePrimeTwoAdicConditions n := by
  rw [strongMR2_iff_fermat2_and_twoAdic hn ho]
  exact and_congr_right fun hF => baseTwoAdic_iff_prime_of_fermat2 hn ho hF

theorem strongLucas_iff_ordinary_and_prime_twoAdic {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) :
    StrongLucas n (P : ZMod n) (Q : ZMod n) ↔
      OrdinaryLucas n (P : ZMod n) (Q : ZMod n) ∧ LucasPrimeTwoAdicConditions n P Q hQ := by
  rw [strongLucas_iff_ordinary_and_twoAdic hn ho P Q hQ]
  exact and_congr_right fun hL => lucasTwoAdic_iff_prime_of_ordinary ho P Q hQ hL

/-- Actual Boolean SS, with the single guarded parameter outside every
prime quantifier. The ordinary components retain all prime-power lift
obligations; replacing those components by primewise passes would be false. -/
theorem bpswSS_iff_ordinary_and_prime_twoAdic (n : ℕ) :
    bpswSS n = true ↔ n = 2 ∨ ∃ k : ℕ, ∃ hg : InputGuards n k,
      Fermat2 n ∧ OrdinaryLucas n 1 (selfridgeQ k : ZMod n) ∧
      BasePrimeTwoAdicConditions n ∧
      LucasPrimeTwoAdicConditions n 1 (selfridgeQ k) hg.2.2.2.2 := by
  rw [bpswSS_spec]
  constructor
  · rintro (htwo | ⟨k, hg, hM, hS⟩)
    · exact Or.inl htwo
    · have hbase := (strongMR2_iff_fermat2_and_prime_twoAdic (by have := hg.1; omega)
        hg.2.1).mp hM
      have hlu := (strongLucas_iff_ordinary_and_prime_twoAdic (by have := hg.1; omega)
        hg.2.1 1 (selfridgeQ k) hg.2.2.2.2).mp (by simpa only [Int.cast_one] using hS)
      exact Or.inr ⟨k, hg, hbase.1, by simpa only [Int.cast_one] using hlu.1,
        hbase.2, hlu.2⟩
  · rintro (htwo | ⟨k, hg, hF, hL, hB, hC⟩)
    · exact Or.inl htwo
    · refine Or.inr ⟨k, hg, ?_, ?_⟩
      · exact (strongMR2_iff_fermat2_and_prime_twoAdic (by have := hg.1; omega)
          hg.2.1).mpr ⟨hF, hB⟩
      · have hh := (strongLucas_iff_ordinary_and_prime_twoAdic (by have := hg.1; omega)
          hg.2.1 1 (selfridgeQ k) hg.2.2.2.2).mpr
          ⟨by simpa only [Int.cast_one] using hL, hC⟩
        simpa only [Int.cast_one] using hh

#print axioms power_eq_involution_iff_orderOf
#print axioms orderOf_odd_power_twoPart
#print axioms primePower_ratio_power_eq_neg_one_iff_order
#print axioms ordinaryLucas_local_twoPart
#print axioms strongLucas_iff_ordinary_and_twoAdic
#print axioms intPower_eq_iff_primePower_local
#print axioms primePower_scalar_power_eq_neg_one_iff_order
#print axioms strongMR2_iff_fermat2_and_twoAdic
#print axioms fermat2_order_primePower_eq
#print axioms baseTwoAdic_iff_prime_of_fermat2
#print axioms lucasTwoAdic_iff_prime_of_ordinary
#print axioms strongMR2_iff_fermat2_and_prime_twoAdic
#print axioms strongLucas_iff_ordinary_and_prime_twoAdic
#print axioms bpswSS_iff_ordinary_and_prime_twoAdic

end BPSW
