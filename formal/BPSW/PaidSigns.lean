import BPSW.NegFifteenFullNeighbours
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.PaidSigns

/-- A CRT representative meeting the paid predecessor and successor signs. -/
theorem target {a b : ℕ} (ha : Odd a) (hb : Odd b) (hc : a.Coprime b)
    (hx : 5*7*11*13 ∣ a) (hy : 3 ∣ b) :
    ∃ t : ℕ, NegFifteenFullNeighbours.Residues t ∧ t^2 ≡ 1 [MOD 8*a*b] ∧
      t ≡ 1 [MOD 4*a] ∧ 2*b ∣ t+1 := by
  have hb1 : 1 ≤ b := by obtain ⟨k,hk⟩ := hb; omega
  have h2b : Nat.Coprime 2 b := hb.coprime_two_left
  have h8b : Nat.Coprime 8 b := h2b.pow_left 3
  have hcop : (8*a).Coprime b := h8b.mul_left hc
  obtain ⟨t, hta, htb⟩ := Nat.chineseRemainder hcop (4*a+1) (b-1)
  have hA2 : (4*a+1)^2 ≡ 1 [MOD 8*a] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨-(2*(a : ℤ)+1), by ring⟩
  have hB2 : (b-1)^2 ≡ 1 [MOD b] := by
    rw [Nat.modEq_iff_dvd]
    push_cast [Nat.cast_sub hb1]
    exact ⟨2-(b : ℤ), by ring⟩
  have ht2 : t^2 ≡ 1 [MOD 8*a*b] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(hta.pow 2).trans hA2, (htb.pow 2).trans hB2⟩
  have h4a : 4*a ∣ 8*a := ⟨2, by ring⟩
  have hBase : 4*a+1 ≡ 1 [MOD 4*a] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨-1, by ring⟩
  have ht4 := (hta.of_dvd h4a).trans hBase
  have ht8 : t%8 = 5 := by
    have hh := hta.of_dvd (dvd_mul_right 8 a)
    change t % 8 = (4*a+1)%8 at hh
    rw [hh]
    obtain ⟨k,hk⟩ := ha
    omega
  have hbDvd : b ∣ t+1 := by
    have hh := htb.add_right 1
    rw [Nat.sub_add_cancel hb1] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have ht3 : t%3 = 2 := by
    have hh := Nat.modEq_zero_iff_dvd.mpr (hy.trans hbDvd)
    change (t+1)%3 = 0%3 at hh
    omega
  have htOne (p : ℕ) (hp : p ∣ 5*7*11*13) (hp1 : 1 < p) : t%p = 1 := by
    have hh := ht4.of_dvd ((hp.trans hx).trans (dvd_mul_left a 4))
    change t%p = 1%p at hh
    exact hh.trans (Nat.mod_eq_of_lt hp1)
  have hEven : 2 ∣ t+1 := by omega
  exact ⟨t, ⟨ht8, ht3, htOne 5 (by decide) (by decide), htOne 7 (by decide) (by decide),
    htOne 11 (by decide) (by decide), htOne 13 (by decide) (by decide)⟩,
    ht2, ht4, h2b.mul_dvd_of_dvd_of_dvd hEven hbDvd⟩

end BPSW.PaidSigns

#check @BPSW.PaidSigns.target
#print axioms BPSW.PaidSigns.target
