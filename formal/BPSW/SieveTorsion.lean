import BPSW.MasterCrt
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.SieveTorsion

private theorem local_bound {p : ℕ} (hp : p.Prime) (E : ℕ) :
    Nat.card {y : (ZMod p)ˣ // y^E = 1} ≤ Nat.gcd (p-1) E := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let d := Nat.gcd (p-1) E
  have hd : 0 < d := Nat.gcd_pos_of_pos_left E (Nat.sub_pos_of_lt hp.one_lt)
  have hc : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have he (y : (ZMod p)ˣ) : y^E = 1 ↔ y^d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    have hn : orderOf y ∣ p-1 := hc ▸ orderOf_dvd_natCard y
    exact ⟨Nat.dvd_gcd hn, fun h => h.trans (Nat.gcd_dvd_right _ _)⟩
  letI : Fintype {y : (ZMod p)ˣ // y^d = 1} := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hd

/-- CRT separates the E-torsion into cyclic prime coordinates. -/
theorem bound {Q : Finset ℕ} (hQ : MasterCrt.Primes Q) (E : ℕ) :
    Nat.card {y : (ZMod (MasterCrt.modulus Q))ˣ // y^E = 1} ≤
      ∏ p ∈ Q, Nat.gcd (p-1) E := by
  have hsplit (y : (ZMod (modulus Q))ˣ) :
      y^E = 1 ↔ ∀ p : ↥Q, (split hQ y p)^E = 1 := by
    constructor
    · intro hy p
      have hh := congrFun (congrArg (split hQ) hy) p
      rw [map_pow, map_one] at hh
      exact hh
    · intro hy
      apply (split hQ).injective
      rw [map_pow, map_one]
      exact funext hy
  let e : {y : (ZMod (modulus Q))ˣ // y^E = 1} ≃
      (∀ p : ↥Q, {y : (ZMod p.val)ˣ // y^E = 1}) :=
    ((split hQ).toEquiv.subtypeEquiv hsplit).trans Equiv.subtypePiEquivPi
  calc
    _ = Nat.card (∀ p : ↥Q, {y : (ZMod p.val)ˣ // y^E = 1}) := Nat.card_congr e
    _ = ∏ p : ↥Q, Nat.card {y : (ZMod p.val)ˣ // y^E = 1} := Nat.card_pi
    _ ≤ ∏ p : ↥Q, Nat.gcd (p.val-1) E :=
      Finset.prod_le_prod' fun p _ => local_bound (hQ p.val p.property) E
    _ = _ := Finset.prod_coe_sort Q (fun p => Nat.gcd (p-1) E)

end BPSW.SieveTorsion

#check @BPSW.SieveTorsion.bound
#print axioms BPSW.SieveTorsion.bound
