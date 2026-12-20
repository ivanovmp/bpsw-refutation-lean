import BPSW.SieveEscape
import BPSW.SieveExponents

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped Classical
open DirichletCharacter BPSW.SievePage BPSW.SieveLandau

namespace BPSW.SieveLargePrime

private theorem large {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hi : χ.IsPrimitive) (h2 : χ^2 = 1) {D : ℕ} (h : D.factorial^3 < n) :
    ∃ p : ℕ, p.Prime ∧ D < p ∧ p ∣ n := by
  by_contra! hsmall
  have hd : n ∣ D.factorial^3 := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p k hp hk
    by_cases h0 : k = 0
    · simp [h0]
    have hpd : p ∣ n := (dvd_pow_self p h0).trans hk
    have hu : p ≤ D := le_of_not_gt fun h' => hsmall p hp h' hpd
    have hk3 : k ≤ 3 := by
      by_contra! hl
      have hh := (pow_dvd_pow p (show 4 ≤ k by omega)).trans hk
      by_cases he : p = 2
      · subst p
        exact SieveExponents.two hi h2 hh
      · exact SieveExponents.odd hi h2 hp he ((pow_dvd_pow p (by decide : 2 ≤ 4)).trans hh)
    exact (pow_dvd_pow p hk3).trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hu) _)
  exact h.not_ge (Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) hd)

def Splits (D : ℕ) (i : Family) : Prop :=
  ∃ p q : ℕ, ∃ χ : DirichletCharacter ℂ (p*q), p.Prime ∧ D < p ∧ 0 < q ∧
    p.Coprime q ∧ χ.IsPrimitive ∧ χ^2 = 1 ∧ i = ⟨p*q,χ⟩

theorem eventual (D : ℕ) : ∃ B : ℕ, ∀ R : ℕ, B ≤ R →
    Small (scale R) ∧ Single R (scale R) ∧
      ∀ i, Exceptional R (scale R) i → Splits D i := by
  obtain ⟨B,hB⟩ := page
  obtain ⟨C,hC⟩ := SieveEscape.escape ((max 2 D).factorial^3)
  refine ⟨max B C,?_⟩
  intro R hr
  obtain ⟨hb,hc⟩ := max_le_iff.mp hr
  obtain ⟨ha,hs⟩ := hB R hb
  refine ⟨ha,hs,?_⟩
  rintro ⟨n,χ⟩ hi
  have hh := hC R hc _ hi
  have h2 := hs.quadratic _ hi
  obtain ⟨hn,_,hp,hnz,_⟩ := hi
  change NeZero n at hnz
  change 1 < n at hn
  obtain ⟨p,hpr,hD,q,he⟩ := large hp h2 hh
  change n = p*q at he
  subst n
  have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (show p*q ≠ 0 by omega))
  refine ⟨p,q,χ,hpr,(le_max_right _ _).trans_lt hD,hq,?_,hp,h2,rfl⟩
  apply hpr.coprime_iff_not_dvd.mpr
  intro hd
  apply SieveExponents.odd hp h2 hpr (by omega)
  rw [pow_two]
  exact Nat.mul_dvd_mul_left _ hd

end BPSW.SieveLargePrime

#check @BPSW.SieveLargePrime.eventual
#print axioms BPSW.SieveLargePrime.eventual
