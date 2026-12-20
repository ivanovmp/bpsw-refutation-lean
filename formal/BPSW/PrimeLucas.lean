import BPSW.PrimeGuards
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
Prime Lucas acceptance from the original recurrence, via the quadratic algebra
whose generator satisfies omega^2 = P*omega - Q. No assumption that the quadratic
algebra is a field is required: its commutative-ring Frobenius identity suffices.
-/

namespace BPSW

open QuadraticAlgebra

/-- Powers of the quadratic generator have exactly the original Lucas coefficients. -/
theorem lucas_omega_pow_components {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    ((omega : QuadraticAlgebra R (-Q) P) ^ (n + 1)).re = -Q * lucasU P Q n ∧
      ((omega : QuadraticAlgebra R (-Q) P) ^ (n + 1)).im = lucasU P Q (n + 1) := by
  induction n with
  | zero => simp [omega]
  | succ n ih =>
      rw [pow_succ _ (n + 1)]
      simp only [re_mul, im_mul, omega_re, omega_im, mul_zero, mul_one,
        zero_add, add_zero, ih.1, ih.2]
      constructor
      · trivial
      · rw [lucasU_step]
        ring

theorem lucasU_eq_im_omega_pow {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q n = ((omega : QuadraticAlgebra R (-Q) P) ^ n).im := by
  cases n with
  | zero => simp [im_one]
  | succ n => exact (lucas_omega_pow_components P Q n).2.symm

/-- An odd prime passes ordinary Lucas whenever the discriminant 1-4Q is
a quadratic nonresidue, expressed by its actual Jacobi value. -/
theorem prime_ordinaryLucas_of_jacobi {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    OrdinaryLucas p 1 (Q : ZMod p) := by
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
  have hEuler : (1 - 4 * q) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p (1 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa [q] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = -x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (1 - 4 * q)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((1 - 4 * q) ^ (p / 2)) * x := by rw [map_pow]
      _ = -x := by rw [hEuler, map_neg, map_one, neg_one_mul]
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
  have hwp : w ^ p = 1 - w := by
    apply htwoUnit.mul_left_cancel
    calc
      2 * w ^ p = (2 * w - 1) ^ p + 1 := by
        rw [sub_pow_char, mul_pow, htwoP, one_pow]
        ring
      _ = -x + 1 := by rw [show 2 * w - 1 = x from rfl, hxp]
      _ = 2 * (1 - w) := by dsimp [x]; ring
  have hfinal : w ^ (p + 1) = f q := by
    calc
      w ^ (p + 1) = w ^ p * w := pow_succ w p
      _ = (1 - w) * w := by rw [hwp]
      _ = w - w ^ 2 := by ring
      _ = f q := by rw [hw2]; ring
  unfold OrdinaryLucas
  rw [lucasU_eq_im_omega_pow]
  change (w ^ (p + 1)).im = 0
  have hh := congrArg QuadraticAlgebra.im hfinal
  change (w ^ (p + 1)).im = 0 at hh
  exact hh

theorem prime_ordinaryLucas_at_selected {p k : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hk : Selected p k) :
    OrdinaryLucas p 1 (selfridgeQ k : ZMod p) := by
  apply prime_ordinaryLucas_of_jacobi hp hp2 (selfridgeQ k)
  rw [selfridge_discriminant]
  exact hk.1.1

/-- Every prime is accepted by the complete guarded strong specification. -/
theorem completeSS : Complete AcceptsSS := by
  intro p hp
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · apply (prime_acceptsSS_iff_selected_ordinaryLucas hp hp2).mpr
    obtain ⟨k, _hlt, hk⟩ := prime_exists_selected_lt hp hp2
    exact ⟨k, hk, prime_ordinaryLucas_at_selected hp hp2 hk⟩

theorem completeSW : Complete AcceptsSW :=
  fun p hp => acceptsSS_implies_SW (completeSS p hp)

theorem completeWS : Complete AcceptsWS :=
  fun p hp => acceptsSS_implies_WS (completeSS p hp)

theorem completeWW : Complete AcceptsWW :=
  fun p hp => acceptsSS_implies_WW (completeSS p hp)

/-- The only remaining correctness obligation for the weak variant is soundness. -/
theorem correctWW_iff_soundWW : Correct AcceptsWW ↔ Sound AcceptsWW := by
  constructor
  · exact fun h p hp => (h p).mp hp
  · exact fun h p => ⟨h p, completeWW p⟩

/-- The only remaining correctness obligation for the strong variant is soundness. -/
theorem correctSS_iff_soundSS : Correct AcceptsSS ↔ Sound AcceptsSS := by
  constructor
  · exact fun h p hp => (h p).mp hp
  · exact fun h p => ⟨h p, completeSS p⟩

#print axioms lucas_omega_pow_components
#print axioms prime_ordinaryLucas_of_jacobi
#print axioms prime_ordinaryLucas_at_selected
#print axioms completeSS
#print axioms completeSW
#print axioms completeWS
#print axioms completeWW
#print axioms correctWW_iff_soundWW
#print axioms correctSS_iff_soundSS

end BPSW
