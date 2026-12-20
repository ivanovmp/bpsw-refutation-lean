import BPSW.SieveSupply

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.SieveSigns

/-- Units whose square is one. -/
def signs (m : ℕ) : Subgroup (ZMod m)ˣ where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change x ^ 2 = 1 at hx
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1
    rw [mul_pow, hx, hy, mul_one]
  inv_mem' {x} hx := by
    change x ^ 2 = 1 at hx
    change x⁻¹ ^ 2 = 1
    rw [inv_pow, hx, inv_one]

@[simp] theorem mem_signs {m : ℕ} (x : (ZMod m)ˣ) :
    x ∈ signs m ↔ x ^ 2 = 1 := Iff.rfl

private theorem split_iff {W : Finset ℕ} (hW : Primes W) (x : (ZMod (modulus W))ˣ) :
    x ∈ signs (modulus W) ↔ ∀ p : ↥W, split hW x p ∈ signs p.val := by
  simp only [mem_signs]
  constructor
  · intro hx p
    have h := congrFun (congrArg (split hW) hx) p
    rw [map_pow, map_one] at h
    exact h
  · intro h
    apply (split hW).injective
    rw [map_pow, map_one]
    exact funext h

private theorem card_signs_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    Nat.card (signs p) = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (2 < p) := ⟨h2⟩
  let T : Finset (ZMod p)ˣ := {1, -1}
  have e : ↥(signs p) ≃ ↥T := Equiv.subtypeEquivRight fun x => by
    rw [mem_signs]
    change x ^ 2 = 1 ↔ x ∈ ({1, -1} : Finset (ZMod p)ˣ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      exact Units.eq_or_eq_neg_of_sq_eq_sq x 1 (by simpa only [one_pow] using hx)
    · rintro (rfl | rfl) <;> simp
  have hn : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro he
    exact ZMod.neg_one_ne_one (congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [T, hn]

theorem index_mul_g {W : Finset ℕ} (hW : Primes W) (h2 : ∀ p ∈ W, 2 < p) :
    ((signs (modulus W)).index : ℝ) * SieveLoss.g W = 1 := by
  let e : ↥(signs (modulus W)) ≃ (∀ p : ↥W, ↥(signs p.val)) :=
    ((split hW).toEquiv.subtypeEquiv (split_iff hW)).trans Equiv.subtypePiEquivPi
  have hSigns : Nat.card (signs (modulus W)) = ∏ p ∈ W, (2 : ℕ) := by
    rw [Nat.card_congr e, Nat.card_pi]
    calc
      _ = ∏ _ : ↥W, (2 : ℕ) := Finset.prod_congr rfl fun p _ =>
        card_signs_prime (hW p.val p.property) (h2 p.val p.property)
      _ = _ := Finset.prod_coe_sort W (fun _ => 2)
  have hUnits : Nat.card (ZMod (modulus W))ˣ = ∏ p ∈ W, (p - 1) := by
    rw [Nat.card_congr (split hW).toEquiv, Nat.card_pi]
    calc
      _ = ∏ p : ↥W, (p.val - 1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        letI : NeZero p.val := ⟨(hW p.val p.property).ne_zero⟩
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hW p.val p.property)]
      _ = _ := Finset.prod_coe_sort W (fun p => p - 1)
  have he := (signs (modulus W)).card_mul_index
  rw [hSigns, hUnits] at he
  have hreal : (∏ p ∈ W, (2 : ℝ)) * ((signs (modulus W)).index : ℝ) =
      ∏ p ∈ W, ((p : ℝ) - 1) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at hh
    rw [hh]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hW p hp).one_le, Nat.cast_one]
  have hpos : 0 < ∏ p ∈ W, ((p : ℝ) - 1) := by
    exact Finset.prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (hW p hp).one_lt)
  change ((signs (modulus W)).index : ℝ) * (∏ p ∈ W, 2 / ((p : ℝ) - 1)) = 1
  rw [Finset.prod_div_distrib, ← mul_div_assoc,
    mul_comm ((signs (modulus W)).index : ℝ), hreal, div_self hpos.ne']

/-- The neutral class modulo the signs records exactly the primes
in the modulus that divide the difference of squares. -/
theorem quotient_eq_one_iff {W : Finset ℕ} (hW : Primes W) {a : ℕ} (ha : 1 < a)
    (x : (ZMod (modulus W))ˣ) (hx : (x : ZMod (modulus W)) = a) :
    QuotientGroup.mk' (signs (modulus W)) x = 1 ↔ W ⊆ SieveSubtract.hits a := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, split_iff hW]
  have ha2 : 1 < a ^ 2 := one_lt_pow₀ ha (by decide)
  have hOne (p : ↥W) : split hW x p ∈ signs p.val ↔ p.val ∈ SieveSubtract.hits a := by
    rw [mem_signs, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, split_nat hW x a hx]
    rw [SieveSubtract.hits, Nat.mem_primeFactors]
    have hd : p.val ∣ a ^ 2 - 1 ↔ (a : ZMod p.val) ^ 2 = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha2.le, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact ⟨fun h => ⟨hW p.val p.property, hd.mpr h, (Nat.sub_pos_of_lt ha2).ne'⟩,
      fun h => hd.mp h.2.1⟩
  exact ⟨fun h p hp => (hOne ⟨p,hp⟩).mp (h ⟨p,hp⟩),
    fun h p => (hOne p).mpr (h p.property)⟩

end BPSW.SieveSigns

#check @BPSW.SieveSigns.mem_signs
#check @BPSW.SieveSigns.index_mul_g
#check @BPSW.SieveSigns.quotient_eq_one_iff
#print axioms BPSW.SieveSigns.mem_signs
#print axioms BPSW.SieveSigns.index_mul_g
#print axioms BPSW.SieveSigns.quotient_eq_one_iff
