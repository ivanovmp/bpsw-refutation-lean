import BPSW.LucasRank
import ProofBranch.FermatLifting

/-!
Exact stability of scalar multiplicative orders at prime powers. The proof
uses the actual integer power congruences and successive square-zero steps,
without assuming a theorem about the kernel of reduction on unit groups.
-/

namespace BPSW

theorem base_primePower_succ_lift {p m z e : ℕ} (hp : Nat.Prime p) (b : ℤ)
    (hb : b.natAbs.Coprime p) (hm : m.Coprime p) (he : 0 < e)
    (hmain : (b : ZMod (p ^ (e + 1))) ^ m = 1)
    (hres : (b : ZMod (p ^ e)) ^ z = 1) :
    (b : ZMod (p ^ (e + 1))) ^ z = 1 := by
  let R := ZMod (p ^ (e + 1))
  have huR : IsUnit (b : R) := intCast_isUnit_of_coprime b (p ^ (e + 1))
    (hb.pow_right (e + 1))
  obtain ⟨u, hu⟩ := huR
  have hum : u ^ m = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hmain
  have hzInt : ((p ^ e : ℕ) : ℤ) ∣ b ^ z - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp
    push_cast
    exact sub_eq_zero.mpr hres
  obtain ⟨c, hc⟩ := hzInt
  have hdiff : (b : R) ^ z - 1 = (p : R) ^ e * (c : R) := by
    have hh := congrArg (Int.castRingHom R) hc
    simpa only [map_sub, map_pow, map_one, map_mul, map_natCast,
      Int.coe_castRingHom, Nat.cast_pow] using hh
  have hpR : (p : R) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have hp2e : ((p : R) ^ e) ^ 2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega : e + 1 ≤ e * 2) hpR
  have hsq : ((b : R) ^ z - 1) ^ 2 = 0 := by
    rw [hdiff, mul_pow, hp2e, zero_mul]
  have hann : (p : R) * ((b : R) ^ z - 1) = 0 := by
    rw [hdiff, ← mul_assoc, ← pow_succ', hpR, zero_mul]
  have hlift : (b : R) ^ (p * z) = 1 := by
    have hh := pow_eq_of_square_zero_sub ((b : R) ^ z) 1 p hp.pos hsq hann
    simpa only [one_pow, ← pow_mul, Nat.mul_comm z p] using hh
  have huplift : u ^ (p * z) = (1 : Rˣ) ^ (p * z) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow, hu] using hlift
  have hum' : u ^ m = (1 : Rˣ) ^ m := by simpa only [one_pow] using hum
  have hfinal := units_pow_eq_of_coprime u 1 m p z hm hum' huplift
  have hh := congrArg (fun a : Rˣ => (a : R)) hfinal
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow, hu] using hh

/-- Every residual root of unity lifts when another actual root index is
coprime to p. This holds for p = 2 as well as odd primes. -/
theorem base_primePower_lift_of_residual_one {p m z E : ℕ}
    (hp : Nat.Prime p) (b : ℤ) (hb : b.natAbs.Coprime p)
    (hm : m.Coprime p) (hE : 0 < E)
    (hmain : (b : ZMod (p ^ E)) ^ m = 1)
    (hres : (b : ZMod p) ^ z = 1) :
    (b : ZMod (p ^ E)) ^ z = 1 := by
  have aux : ∀ t : ℕ, 0 < t → (b : ZMod (p ^ t)) ^ m = 1 →
      (b : ZMod (p ^ t)) ^ z = 1 := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
        intro _ht htop
        cases t with
        | zero =>
            have hdiv : p ^ (0 + 1) ∣ p := by simp
            have hbase := congrArg (ZMod.castHom hdiv (ZMod (p ^ (0 + 1)))) hres
            simpa only [map_pow, map_intCast, map_one] using hbase
        | succ e =>
            have hdiv : p ^ (e + 1) ∣ p ^ (e + 1 + 1) := pow_dvd_pow p (by omega)
            have hdown := congrArg (ZMod.castHom hdiv (ZMod (p ^ (e + 1)))) htop
            simp only [map_pow, map_intCast, map_one] at hdown
            exact base_primePower_succ_lift hp b hb hm (by omega) htop
              (ih (by omega) hdown)
  exact aux E hE hmain

theorem baseOrder_dvd_of_dvd_modulus (b : ℤ) {N M : ℕ} (hNM : N ∣ M) :
    orderOf (b : ZMod N) ∣ orderOf (b : ZMod M) := by
  have hd := orderOf_map_dvd (ZMod.castHom hNM (ZMod N)).toMonoidHom
    (b : ZMod M)
  change orderOf ((ZMod.castHom hNM (ZMod N)) (b : ZMod M)) ∣ _ at hd
  simpa only [map_intCast] using hd

/-- The order itself is unchanged, not merely bounded by a residual index. -/
theorem baseOrder_primePower_eq_of_one {p m E : ℕ} (hp : Nat.Prime p)
    (b : ℤ) (hb : b.natAbs.Coprime p) (hm : m.Coprime p) (hE : 0 < E)
    (hmain : (b : ZMod (p ^ E)) ^ m = 1) :
    orderOf (b : ZMod (p ^ E)) = orderOf (b : ZMod p) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact base_primePower_lift_of_residual_one hp b hb hm hE hmain
      (pow_orderOf_eq_one _)
  · exact baseOrder_dvd_of_dvd_modulus b (dvd_pow_self p hE.ne')

theorem baseOrder_primePower_eq_of_fermat_lift {p E : ℕ} (hp : Nat.Prime p)
    (b : ℤ) (hb : b.natAbs.Coprime p) (hE : 0 < E)
    (hlift : (b : ZMod (p ^ E)) ^ (p - 1) = 1) :
    orderOf (b : ZMod (p ^ E)) = orderOf (b : ZMod p) := by
  apply baseOrder_primePower_eq_of_one hp b hb _ hE hlift
  exact (Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p)

/-- The two local Fermat conditions suffice at each prime-power modulus. -/
theorem base_pow_eq_one_of_local_conditions {p E m : ℕ} (hp : Nat.Prime p)
    (b : ℤ) (hb : b.natAbs.Coprime p) (hE : 0 < E)
    (horder : orderOf (b : ZMod p) ∣ m)
    (hlift : (b : ZMod (p ^ E)) ^ (p - 1) = 1) :
    (b : ZMod (p ^ E)) ^ m = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [baseOrder_primePower_eq_of_fermat_lift hp b hb hE hlift]
  exact horder

#print axioms base_primePower_succ_lift
#print axioms base_primePower_lift_of_residual_one
#print axioms baseOrder_primePower_eq_of_one
#print axioms baseOrder_primePower_eq_of_fermat_lift
#print axioms base_pow_eq_one_of_local_conditions

end BPSW
