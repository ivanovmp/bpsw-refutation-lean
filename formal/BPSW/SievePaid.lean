import BPSW.SieveLift

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.NegFifteenFullNeighbours BPSW.SieveLift

namespace BPSW.SievePaid

abbrev small := 8 * 3 * 5 * 7 * 11 * 13

variable {a b d t A : ℕ}

theorem residues (ht : Residues t) (ha : a ≡ t [MOD small]) : Residues a := by
  have hh (r : ℕ) (hr : r ∣ small) : a % r = t % r := ha.of_dvd hr
  exact ⟨(hh 8 (by decide)).trans ht.1,
    (hh 3 (by decide)).trans ht.2.1,
    (hh 5 (by decide)).trans ht.2.2.1,
    (hh 7 (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide)).trans ht.2.2.2.2.2⟩

private theorem fixed {r : ℕ} [NeZero r] (hr : r ∣ d)
    (x : (ZMod d)ˣ) (he : Nat.totient r ∣ A)
    (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) :
    a ≡ t [MOD r] := by
  have hc : Nat.card (ZMod r)ˣ = Nat.totient r := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have hx : ZMod.unitsMap hr (x^A) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (hc ▸ he))
  have hy : ZMod.castHom hr (ZMod r) (↑(x ^ A) : ZMod d) = 1 := by
    have hu := congrArg (fun u : (ZMod r)ˣ => (u : ZMod r)) hx
    rw [ZMod.unitsMap_val] at hu
    exact hu
  have hu := congrArg (ZMod.castHom hr (ZMod r)) ha
  rw [map_mul,map_natCast,hy,mul_one,map_natCast] at hu
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hu

theorem paid_residues (hd : small ∣ d) (ht : Residues t)
    (x : (ZMod d)ˣ) (hA : 60 ∣ A) (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) :
    Residues a := by
  have hh (r : ℕ) [NeZero r] (hr : r ∣ small) (he : Nat.totient r ∣ 60) :
      a % r = t % r := fixed (hr.trans hd) x (he.trans hA) ha
  exact ⟨(hh 8 (by decide) (by decide)).trans ht.1,
    (hh 3 (by decide) (by decide)).trans ht.2.1,
    (hh 5 (by decide) (by decide)).trans ht.2.2.1,
    (hh 7 (by decide) (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide) (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide) (by decide)).trans ht.2.2.2.2.2⟩

theorem lift [NeZero d] (hd : small ∣ d) (ht : Residues t) (ht2 : t^2 ≡ 1 [MOD d])
    (x : (ZMod d)ˣ) (hA : 60 ∣ A) :
    ∃ b : ℕ, b.Coprime d ∧ Residues b ∧ safe d b ∧
      (b : ZMod d) * (↑(x ^ A) : ZMod d) = t := by
  have hr : (t : ZMod d)^2 = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht2
  let y : (ZMod d)ˣ := ⟨t,t,by rw [← sq,hr],by rw [← sq,hr]⟩
  let v := y * (x ^ A)⁻¹
  let a := (v : ZMod d).val
  have hu : (a : ZMod d) = (v : ZMod d) := ZMod.natCast_zmod_val _
  have ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t := by
    rw [hu,← Units.val_mul,show v * x^A = y by simp [v]]
  have hs := paid_residues hd ht x hA ha
  obtain ⟨b,hb,hc⟩ := exists_safe (NeZero.pos d) ((by decide : 8 ∣ small).trans hd) hs.1
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  refine ⟨b,?_,residues hs (hb.of_dvd hd),hc,by rw [h,ha]⟩
  exact (ZMod.isUnit_iff_coprime b d).mp (by rw [h,hu]; exact v.isUnit)

end BPSW.SievePaid

#check @BPSW.SievePaid.residues
#check @BPSW.SievePaid.paid_residues
#check @BPSW.SievePaid.lift
#print axioms BPSW.SievePaid.residues
#print axioms BPSW.SievePaid.paid_residues
#print axioms BPSW.SievePaid.lift
