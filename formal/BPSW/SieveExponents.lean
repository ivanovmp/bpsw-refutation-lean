import BPSW.PrimitiveSupport
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.SieveExponents

/-- A unit reducing to 1 modulo d is a square whenever a lift r
satisfies 2r = d and r² = 0 modulo n. -/
private theorem kernel_square {n d r : ℕ} [NeZero n] (hd : d ∣ n)
    (hr : n ∣ r^2) (hlin : (2 : ZMod n) * (r : ZMod n) = d)
    (u : (ZMod n)ˣ) (hu : ZMod.unitsMap hd u = 1) :
    ∃ x : ZMod n, x^2 = (u : ZMod n) := by
  have hCast := congrArg (fun z : (ZMod d)ˣ => (z : ZMod d)) hu
  rw [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (u : ZMod n), ZMod.cast_natCast hd,
    Units.val_one] at hCast
  have hdvd : (d : ℤ) ∣ ((u : ZMod n).val : ℤ) - 1 := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((u : ZMod n).val : ℤ) d).mp ?_
    simpa only [Int.cast_natCast, Int.cast_one] using hCast.symm
  obtain ⟨k, hk⟩ := hdvd
  have he : ((u : ZMod n).val : ℤ) = 1 + (d : ℤ) * k := by
    linear_combination hk
  have hval : (u : ZMod n) = 1 + (d : ZMod n) * (k : ZMod n) := by
    have hh := congrArg (fun t : ℤ => (t : ZMod n)) he
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_one,
      ZMod.natCast_zmod_val] using hh
  have hs : (r : ZMod n)^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hr
  refine ⟨1 + (r : ZMod n) * (k : ZMod n), ?_⟩
  calc
    _ = 1 + (2 * (r : ZMod n)) * (k : ZMod n) + (r : ZMod n)^2 * (k : ZMod n)^2 := by ring
    _ = _ := by rw [hlin, hs, zero_mul, add_zero, ← hval]

private theorem no_square_kernel {n p r : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (h2 : χ^2 = 1) (hp : p.Prime) (hd : p ∣ n)
    (hr : n ∣ r^2) (hlin : (2 : ZMod n) * (r : ZMod n) = (n / p : ℕ)) : False := by
  obtain ⟨u,hu,hne⟩ := (PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses χ).mp hχ p hp hd
  obtain ⟨x,hx⟩ := kernel_square (Nat.div_dvd_of_dvd hd) hr hlin u hu
  have hxUnit : IsUnit x := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hx.symm ▸ u.isUnit)
  have he : (χ ^ 2) x = 1 := by rw [h2, MulChar.one_apply hxUnit]
  rw [MulChar.pow_apply' _ (by decide), ← map_pow, hx] at he
  exact hne he

theorem odd {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (h2 : χ^2 = 1) {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ¬p^2 ∣ n := by
  intro hpp
  have hd : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hpp
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hne
  obtain ⟨v, hv⟩ := hpp
  have hQuot : n / p = p * v := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    exact (Nat.div_mul_cancel hd).trans (hv.trans (by ring))
  let r := (t+1) * (n/p)
  have hSq : n ∣ (n/p)^2 := ⟨v, by rw [hQuot, hv]; ring⟩
  have hr : n ∣ r^2 := by
    change n ∣ ((t+1) * (n/p))^2
    rw [mul_pow]
    exact hSq.trans (dvd_mul_left _ _)
  have hlin : 2*r = n/p + n := by
    calc
      _ = n/p + p * (n/p) := by dsimp only [r]; rw [ht]; ring
      _ = _ := by rw [Nat.mul_div_cancel' hd]
  apply no_square_kernel hχ h2 hp hd hr
  simpa using congrArg (fun a : ℕ => (a : ZMod n)) hlin

theorem two {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (h2 : χ^2 = 1) : ¬16 ∣ n := by
  intro h16
  have h4 : 4 ∣ n := (by decide : 4 ∣ 16).trans h16
  have hd : 2 ∣ n := (by decide : 2 ∣ 16).trans h16
  obtain ⟨v,hv⟩ := h16
  let r := n / 4
  have hQuot : r = 4 * v := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4)
    exact (Nat.div_mul_cancel h4).trans (hv.trans (by ring))
  have hr : n ∣ r^2 := ⟨v, by rw [hQuot, hv]; ring⟩
  have hlin : 2*r = n/2 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    calc
      _ = 4*r := by ring
      _ = n := Nat.mul_div_cancel' h4
      _ = _ := (Nat.div_mul_cancel hd).symm
  apply no_square_kernel hχ h2 Nat.prime_two hd hr
  simpa using congrArg (fun a : ℕ => (a : ZMod n)) hlin

end BPSW.SieveExponents

#check @BPSW.SieveExponents.odd
#check @BPSW.SieveExponents.two
#print axioms BPSW.SieveExponents.odd
#print axioms BPSW.SieveExponents.two
