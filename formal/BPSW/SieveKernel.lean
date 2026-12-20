import BPSW.SieveBound
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

set_option Elab.async false

open scoped Classical

namespace BPSW.SieveKernel

variable {Q r : ℕ}

theorem square_dvd (hd : r ∣ Q) : r ^ 2 ∣ Q * r := by
  simpa only [pow_two] using (mul_dvd_mul hd (dvd_refl r) : r * r ∣ Q * r)

abbrev reduce (Q r : ℕ) : (ZMod (Q * r))ˣ →* (ZMod Q)ˣ :=
  ZMod.unitsMap (dvd_mul_right Q r)

abbrev reduceSquare (hd : r ∣ Q) : (ZMod (Q * r))ˣ →* (ZMod (r ^ 2))ˣ :=
  ZMod.unitsMap (square_dvd hd)

/-- The subgroup preserving both the quotient class modulo Q and the
specified square-modulus residue. -/
def joint (hd : r ∣ Q) (H : Subgroup (ZMod Q)ˣ) : Subgroup (ZMod (Q * r))ˣ :=
  H.comap (reduce Q r) ⊓ (reduceSquare hd).ker

private theorem lcm_eq (hd : r ∣ Q) (hs : Squarefree Q) :
    Nat.lcm Q (r ^ 2) = Q * r := by
  obtain ⟨q, hq⟩ := hd
  have hc : r.Coprime q := Nat.coprime_of_squarefree_mul (hq ▸ hs)
  rw [hq, pow_two, Nat.lcm_mul_left, hc.symm.lcm_eq_mul, Nat.mul_assoc]

/-- Equality under both reductions determines the original unit. -/
theorem eq_of_reductions [NeZero Q] (hr : r.Prime) (hd : r ∣ Q) (hs : Squarefree Q)
    {x y : (ZMod (Q * r))ˣ} (hQ : reduce Q r x = reduce Q r y)
    (hr2 : reduceSquare hd x = reduceSquare hd y) : x = y := by
  letI : NeZero (Q * r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  let a := (x : ZMod (Q * r)).val
  let b := (y : ZMod (Q * r)).val
  have ha : (x : ZMod (Q * r)) = a := (ZMod.natCast_zmod_val _).symm
  have hb : (y : ZMod (Q * r)) = b := (ZMod.natCast_zmod_val _).symm
  have hModQ : a ≡ b [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff a b Q).mp
    have h := congrArg (fun u : (ZMod Q)ˣ => (u : ZMod Q)) hQ
    simpa only [reduce, ZMod.unitsMap_val, ha, hb, ZMod.cast_natCast (dvd_mul_right Q r)] using h
  have hModSquare : a ≡ b [MOD r ^ 2] := by
    apply (ZMod.natCast_eq_natCast_iff a b (r ^ 2)).mp
    have h := congrArg (fun u : (ZMod (r ^ 2))ˣ => (u : ZMod (r ^ 2))) hr2
    simpa only [reduceSquare, ZMod.unitsMap_val, ha, hb, ZMod.cast_natCast (square_dvd hd)] using h
  apply Units.ext
  rw [ha, hb, ZMod.natCast_eq_natCast_iff, ← lcm_eq hd hs]
  exact Nat.mod_lcm hModQ hModSquare

/-- The extra square-modulus congruence costs at least a factor r in
the index compared with the given subgroup modulo Q. -/
theorem index_le [NeZero Q] (hr : r.Prime) (hd : r ∣ Q) (hs : Squarefree Q)
    (H : Subgroup (ZMod Q)ˣ) : r * H.index ≤ (joint hd H).index := by
  letI : NeZero (Q * r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  let J := joint hd H
  let f (x : J) : H := ⟨reduce Q r x.val, x.property.1⟩
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    have h1 : reduce Q r x.val = reduce Q r y.val := congrArg (fun u : H => u.val) heq
    have hx : reduceSquare hd x.val = 1 := x.property.2
    have hy : reduceSquare hd y.val = 1 := y.property.2
    exact eq_of_reductions hr hd hs h1 (hx.trans hy.symm)
  have hc : Nat.card J ≤ Nat.card H := Nat.card_le_card_of_injective f hf
  have hUnit : Nat.card (ZMod (Q * r))ˣ = r * Nat.card (ZMod Q)ˣ := by
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rw [Nat.mul_comm Q r, Nat.totient_mul_of_prime_of_dvd hr hd]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ↥H))
  calc
    Nat.card H * (r * H.index) = r * Nat.card (ZMod Q)ˣ := by rw [← H.card_mul_index]; ac_rfl
    _ = Nat.card (ZMod (Q * r))ˣ := hUnit.symm
    _ = Nat.card J * J.index := J.card_mul_index.symm
    _ ≤ _ := Nat.mul_le_mul_right J.index hc

/-- A class modulo the joint subgroup is precisely a simultaneous choice
of quotient class at Q and unit residue at r². -/
theorem quotient_eq_iff (hd : r ∣ Q) (H : Subgroup (ZMod Q)ˣ) (x y : (ZMod (Q * r))ˣ) :
    QuotientGroup.mk' (joint hd H) x = QuotientGroup.mk' (joint hd H) y ↔
      QuotientGroup.mk' H (reduce Q r x) = QuotientGroup.mk' H (reduce Q r y) ∧
        reduceSquare hd x = reduceSquare hd y := by
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  change (reduce Q r (x / y) ∈ H ∧ reduceSquare hd (x / y) = 1) ↔ _
  rw [map_div, map_div, div_eq_one]

end BPSW.SieveKernel

#check @BPSW.SieveKernel.eq_of_reductions
#check @BPSW.SieveKernel.index_le
#check @BPSW.SieveKernel.quotient_eq_iff
#print axioms BPSW.SieveKernel.eq_of_reductions
#print axioms BPSW.SieveKernel.index_le
#print axioms BPSW.SieveKernel.quotient_eq_iff
