import BPSW.TwoAdicSynchronization

/-!
The prime half-period is the distinguished scalar Jacobi(Q,p).
The quadratic algebra is only a commutative ring; no field instance or
irreducibility assumption is postulated.  The Frobenius argument below
exports the root-power facts whose recurrence consequences were proved
in PrimeLucas and LucasLifting.
-/

namespace BPSW

open QuadraticAlgebra

theorem prime_omega_frobenius_twice {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) :
    2 * (omega : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) ^ p =
      1 + algebraMap (ZMod p) _ (jacobiSym (1 - 4 * Q) p : ZMod p) *
        (2 * omega - 1) := by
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
  have hEuler : (1 - 4 * q) ^ (p / 2) = (jacobiSym (1 - 4 * Q) p : ZMod p) := by
    have he := legendreSym.eq_pow p (1 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    simpa [q] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = f (jacobiSym (1 - 4 * Q) p : ZMod p) * x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (1 - 4 * q)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((1 - 4 * q) ^ (p / 2)) * x := by rw [map_pow]
      _ = _ := by rw [hEuler]
  have htwoP : (2 : A) ^ p = 2 := by
    have hh := congrArg f (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hh
  change 2 * w ^ p = 1 + f (jacobiSym (1 - 4 * Q) p : ZMod p) * x
  calc
    2 * w ^ p = (2 * w - 1) ^ p + 1 := by
      rw [sub_pow_char, mul_pow, htwoP, one_pow]
      ring
    _ = _ := by rw [show 2 * w - 1 = x from rfl, hxp]; ring

theorem prime_omega_pow_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    (omega : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) ^ (p - 1) = 1 := by
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  have h2 : IsUnit (2 : A) := by
    have hh := ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))).map (algebraMap (ZMod p) A)
    simpa only [Nat.cast_ofNat, map_ofNat] using hh
  have hf := prime_omega_frobenius_twice hp hp2 Q
  rw [hJ] at hf
  norm_num at hf
  have hw : (omega : A) ^ p = omega := by
    apply h2.mul_left_cancel
    linear_combination hf
  have hwU := lucasOmega_isUnit (1 : ZMod p) (Q : ZMod p)
    (intCast_isUnit_of_coprime Q p hQ)
  apply hwU.mul_right_cancel
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p from hp.one_lt.le), hw, one_mul]

theorem prime_omega_pow_inert {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    (omega : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) ^ (p + 1) =
      algebraMap (ZMod p) _ (Q : ZMod p) := by
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  have h2 : IsUnit (2 : A) := by
    have hh := ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))).map (algebraMap (ZMod p) A)
    simpa only [Nat.cast_ofNat, map_ofNat] using hh
  have hf := prime_omega_frobenius_twice hp hp2 Q
  rw [hJ] at hf
  norm_num at hf
  have hw : (omega : A) ^ p = 1 - omega := by
    apply h2.mul_left_cancel
    linear_combination hf
  have hw2 : (omega : A) ^ 2 = omega - algebraMap (ZMod p) A (Q : ZMod p) := by
    ext <;> simp [A, pow_two]
  calc
    (omega : A) ^ (p + 1) = (1 - omega) * omega := by rw [pow_succ, hw]
    _ = omega - omega ^ 2 := by ring
    _ = _ := by rw [hw2]; ring

theorem lucasRatio_pow_mul_scalar {R : Type*} [CommRing R] (P Q : R)
    (hQ : IsUnit Q) (m : ℕ) :
    (lucasRatio P Q hQ ^ m : QuadraticAlgebra R (-Q) P) *
        algebraMap R _ (Q ^ m) = (omega : QuadraticAlgebra R (-Q) P) ^ (2 * m) := by
  let A := QuadraticAlgebra R (-Q) P
  have hmul : (lucasRatio P Q hQ : A) * star (omega : A) = omega := by
    have hh := congrArg (fun u : Aˣ => (u : A))
      (div_mul_cancel (lucasOmegaUnit P Q hQ) (lucasStarOmegaUnit P Q hQ))
    simpa only [lucasRatio, Units.val_mul, coe_lucasOmegaUnit, coe_lucasStarOmegaUnit] using hh
  have hnorm : (omega : A) * star omega = algebraMap R A Q := by
    ext <;> simp [A, omega, algebraMap_eq]
  have hrel : (lucasRatio P Q hQ : A) * algebraMap R A Q = (omega : A) ^ 2 := by
    rw [← hnorm]
    calc
      (lucasRatio P Q hQ : A) * (omega * star omega) =
          omega * ((lucasRatio P Q hQ : A) * star omega) := by ring
      _ = omega ^ 2 := by rw [hmul, pow_two]
  calc
    (lucasRatio P Q hQ ^ m : A) * algebraMap R A (Q ^ m) =
        ((lucasRatio P Q hQ : A) * algebraMap R A Q) ^ m := by
      rw [mul_pow, map_pow]
    _ = ((omega : A) ^ 2) ^ m := by rw [hrel]
    _ = _ := (pow_mul _ _ _).symm

theorem prime_lucasRatio_half_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    (lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ) ^
        ((p - 1) / 2) : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) =
      algebraMap (ZMod p) _ (jacobiSym Q p : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  let m := (p - 1) / 2
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hm : 2 * m = p - 1 := by dsimp [m]; omega
  have hEuler : (Q : ZMod p) ^ m = (jacobiSym Q p : ZMod p) := by
    have he := legendreSym.eq_pow p Q
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    have heq : m = p / 2 := by dsimp [m]; omega
    simpa only [heq] using he.symm
  have hJQ : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hsq : (f (jacobiSym Q p : ZMod p)) ^ 2 = 1 := by
    have hh := congrArg (fun z : ℤ => f (z : ZMod p)) (jacobiSym.sq_one hJQ)
    simpa only [Int.cast_pow, Int.cast_one, map_pow, map_one] using hh
  apply ((intCast_isUnit_of_coprime Q p hQ).map f |>.pow m).mul_right_cancel
  change _ * (f (Q : ZMod p)) ^ m = _ * (f (Q : ZMod p)) ^ m
  rw [← map_pow]
  calc
    _ = (omega : A) ^ (2 * m) := lucasRatio_pow_mul_scalar _ _ _ m
    _ = 1 := by rw [hm]; exact prime_omega_pow_split hp hp2 Q hQ hJ
    _ = f (jacobiSym Q p : ZMod p) * f ((Q : ZMod p) ^ m) := by
      rw [hEuler, ← pow_two, hsq]

theorem prime_lucasRatio_half_inert {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    (lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ) ^
        ((p + 1) / 2) : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) =
      algebraMap (ZMod p) _ (jacobiSym Q p : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  let m := (p + 1) / 2
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hm : 2 * m = p + 1 := by dsimp [m]; omega
  have hEuler : (Q : ZMod p) ^ m = (Q : ZMod p) * (jacobiSym Q p : ZMod p) := by
    have he := legendreSym.eq_pow p Q
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    have heq : m = p / 2 + 1 := by dsimp [m]; omega
    rw [heq, pow_succ, ← he]
    ring
  have hJQ : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hsq : (f (jacobiSym Q p : ZMod p)) ^ 2 = 1 := by
    have hh := congrArg (fun z : ℤ => f (z : ZMod p)) (jacobiSym.sq_one hJQ)
    simpa only [Int.cast_pow, Int.cast_one, map_pow, map_one] using hh
  apply ((intCast_isUnit_of_coprime Q p hQ).map f |>.pow m).mul_right_cancel
  change _ * (f (Q : ZMod p)) ^ m = _ * (f (Q : ZMod p)) ^ m
  rw [← map_pow]
  calc
    _ = (omega : A) ^ (2 * m) := lucasRatio_pow_mul_scalar _ _ _ m
    _ = f (Q : ZMod p) := by rw [hm]; exact prime_omega_pow_inert hp hp2 Q hJ
    _ = f (jacobiSym Q p : ZMod p) * f ((Q : ZMod p) ^ m) := by
      rw [hEuler, map_mul]
      calc
        _ = f (Q : ZMod p) * (f (jacobiSym Q p : ZMod p)) ^ 2 := by rw [hsq, mul_one]
        _ = _ := by ring

theorem prime_lucasRatio_half_period {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    (lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ) ^
        (((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat / 2) :
          QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) =
      algebraMap (ZMod p) _ (jacobiSym Q p : ZMod p) := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
  · have hi : ((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat = p - 1 := by
      rw [hplus]
      omega
    rw [hi]
    exact prime_lucasRatio_half_split hp hp2 Q hQ hplus
  · have hi : ((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat = p + 1 := by
      rw [hminus]
      omega
    rw [hi]
    exact prime_lucasRatio_half_inert hp hp2 Q hQ hminus

theorem orderOf_even_power_twoPart_zero {G : Type*} [Group G]
    (g : G) {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < orderOf g)
    (hs : (orderOf g).factorization 2 = 1) :
    (orderOf (g ^ m)).factorization 2 = 0 := by
  have h2g : 2 ∣ orderOf g := (Nat.prime_two.dvd_iff_one_le_factorization hg.ne').mpr
    (by omega)
  have hgd : 2 ∣ Nat.gcd (orderOf g) m := Nat.dvd_gcd h2g he
  have hgdpos : Nat.gcd (orderOf g) m ≠ 0 := by
    exact (Nat.gcd_pos_of_pos_left m hg).ne'
  have hf : 1 ≤ (Nat.gcd (orderOf g) m).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hgdpos).mp hgd
  rw [orderOf_pow' g hm.ne', Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply, hs]
  omega

/-- At an inert prime, negative-square Q excludes exactly one factor of two
in the true Lucas rank. This local theorem does not assume a composite input. -/
theorem inert_neg_square_rank_twoPart_ne_one {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q a : ℤ) (ha : Q = -(a ^ 2))
    (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    (lucasRankMod 1 Q p hQ).factorization 2 ≠ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ)
  let m := (p + 1) / 2
  have hodd := hp.odd_of_ne_two hp2
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have haQ : a.natAbs ∣ Q.natAbs := by
    rw [ha, Int.natAbs_neg, Int.natAbs_pow]
    exact dvd_pow_self _ (by decide : 2 ≠ 0)
  have haC : a.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ.of_dvd_left haQ
  have hQchi : jacobiSym Q p = ZMod.χ₄ p := by
    rw [ha, jacobiSym.neg _ hodd, jacobiSym.sq_one' haC, mul_one]
  have hhalf := prime_lucasRatio_half_inert hp hp2 Q hQ hJ
  have heq : lucasRankMod 1 Q p hQ = orderOf g := by
    unfold lucasRankMod
    rw [Int.cast_one]
    rfl
  have hgpos : 0 < orderOf g := by
    rw [← heq]
    exact lucasRankMod_pos 1 Q p hp.ne_zero hQ
  intro hs
  have hsg : (orderOf g).factorization 2 = 1 := by
    rwa [← heq]
  have htwoG : 2 ∣ orderOf g := (Nat.prime_two.dvd_iff_one_le_factorization hgpos.ne').mpr
    (by omega)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h1 | h3
  · have hχ : jacobiSym Q p = 1 := by rw [hQchi, ZMod.χ₄_nat_one_mod_four h1]
    have hpow : g ^ m = 1 := by
      apply Units.ext
      simpa only [g, m, hχ, Int.cast_one, map_one, Units.val_one,
        Units.val_pow_eq_pow_val] using hhalf
    have hdiv : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hpow
    have h2m := htwoG.trans hdiv
    dsimp [m] at h2m
    omega
  · have hχ : jacobiSym Q p = -1 := by rw [hQchi, ZMod.χ₄_nat_three_mod_four h3]
    have hpow : g ^ m = -1 := by
      apply Units.ext
      simpa only [g, m, hχ, Int.cast_neg, Int.cast_one, map_neg, map_one,
        Units.coe_neg_one, Units.val_pow_eq_pow_val] using hhalf
    have hneg : (-1 : Aˣ) ≠ 1 := by
      intro hh
      have hre := congrArg (fun u : Aˣ => (u : A).re) hh
      change (-(1 : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1)).re =
        (1 : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1).re at hre
      have htwo : (2 : ZMod p) = 0 := by
        have hh' : (-1 : ZMod p) = 1 := by
          simpa only [re_neg, re_one] using hre
        linear_combination -hh'
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using htwo)
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    have horder : orderOf (g ^ m) = 2 := by
      apply orderOf_eq_prime (p := 2)
      · rw [hpow]
        apply Units.ext
        change (-1 : A) ^ 2 = 1
        ring
      · rw [hpow]
        exact hneg
    have hmpos : 0 < m := by dsimp [m]; have := hp.two_le; omega
    have hme : 2 ∣ m := by dsimp [m]; omega
    have hz := orderOf_even_power_twoPart_zero g hmpos hme hgpos hsg
    rw [horder] at hz
    rw [Nat.prime_two.factorization_self] at hz
    omega

/-- The Jacobi sign supplies an inert divisor. Synchronization transfers its
local exclusion to every prime divisor, with all multiplicities retained. -/
theorem strongLucas_neg_square_prime_rank_twoPart_ne_one {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q a : ℤ) (ha : Q = -(a ^ 2))
    (hQ : Q.natAbs.Coprime n) (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n))
    {p : ℕ} (hp : Nat.Prime p) (hpn : p ∣ n) :
    (lucasRankMod 1 Q p (hQ.of_dvd_right hpn)).factorization 2 ≠ 1 := by
  obtain ⟨v, hv⟩ := ((strongLucas_iff_ordinary_and_prime_twoAdic hn ho 1 Q hQ).mp
    (by simpa only [Int.cast_one] using hS)).2
  obtain ⟨q, hq, hqn, hqJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hq2 : q ≠ 2 := by
    intro heq
    rw [heq] at hqn
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqn)
  have hh := inert_neg_square_rank_twoPart_ne_one hq hq2 Q a ha
    (hQ.of_dvd_right hqn) hqJ
  rw [hv q hq hqn] at hh
  rwa [hv p hp hpn]

theorem guarded_neg_square_prime_rank_twoPart_ne_one {n k p : ℕ}
    (hg : InputGuards n k) (a : ℤ) (ha : selfridgeQ k = -(a ^ 2))
    (hS : StrongLucas n 1 (selfridgeQ k : ZMod n))
    (hp : Nat.Prime p) (hpn : p ∣ n) :
    (lucasRankMod 1 (selfridgeQ k) p
      ((show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn)).factorization 2 ≠ 1 := by
  apply strongLucas_neg_square_prime_rank_twoPart_ne_one (by have := hg.1; omega)
    hg.2.1 (selfridgeQ k) a ha hg.2.2.2.2 _ hS hp hpn
  rw [selfridge_discriminant]
  exact hg.2.2.2.1.1.1

theorem bpswWS_neg_square_reject_of_prime_rank_twoPart_one {n k p : ℕ}
    (hg : InputGuards n k) (a : ℤ) (ha : selfridgeQ k = -(a ^ 2))
    (hp : Nat.Prime p) (hpn : p ∣ n)
    (hr : (lucasRankMod 1 (selfridgeQ k) p
      ((show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn)).factorization 2 = 1) :
    bpswWS n = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  rcases (bpswWS_spec n).mp hh with hn2 | ⟨j, hj, _hF, hS⟩
  · have := hg.1
    omega
  · have heq := selected_unique hj.2.2.2.1 hg.2.2.2.1
    subst j
    exact guarded_neg_square_prime_rank_twoPart_ne_one hg a ha hS hp hpn hr

theorem bpswSS_neg_square_reject_of_prime_rank_twoPart_one {n k p : ℕ}
    (hg : InputGuards n k) (a : ℤ) (ha : selfridgeQ k = -(a ^ 2))
    (hp : Nat.Prime p) (hpn : p ∣ n)
    (hr : (lucasRankMod 1 (selfridgeQ k) p
      ((show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn)).factorization 2 = 1) :
    bpswSS n = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have hw := (bpswWS_spec n).mpr (acceptsSS_implies_WS ((bpswSS_spec n).mp hh))
  rw [bpswWS_neg_square_reject_of_prime_rank_twoPart_one hg a ha hp hpn hr] at hw
  contradiction

#print axioms prime_omega_frobenius_twice
#print axioms prime_omega_pow_split
#print axioms prime_omega_pow_inert
#print axioms lucasRatio_pow_mul_scalar
#print axioms prime_lucasRatio_half_split
#print axioms prime_lucasRatio_half_inert
#print axioms prime_lucasRatio_half_period
#print axioms orderOf_even_power_twoPart_zero
#print axioms inert_neg_square_rank_twoPart_ne_one
#print axioms strongLucas_neg_square_prime_rank_twoPart_ne_one
#print axioms guarded_neg_square_prime_rank_twoPart_ne_one
#print axioms bpswWS_neg_square_reject_of_prime_rank_twoPart_one
#print axioms bpswSS_neg_square_reject_of_prime_rank_twoPart_one

end BPSW
