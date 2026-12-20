import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.MarkResidue

theorem inverse_class {d v : ℕ} (hd : 0 < d) (hv : v.Coprime d) :
    ∃ r : ℕ, ∀ u : ℕ, u*v ≡ 1 [MOD d] ↔ u ≡ r [MOD d] := by
  letI : NeZero d := ⟨hd.ne'⟩
  let r := ((v : ZMod d)⁻¹).val
  have hr : r*v ≡ 1 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_one]
    change (↑((v : ZMod d)⁻¹).val : ZMod d) * (v : ZMod d) = 1
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one v hv]
  exact ⟨r, fun u =>
    ⟨fun h => Nat.ModEq.cancel_right_of_coprime hv.symm (h.trans hr.symm),
      fun h => (h.mul_right v).trans hr⟩⟩

theorem product_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (u v : ℕ) :
    (∀ p ∈ T, u*v ≡ 1 [MOD p]) ↔ u*v ≡ 1 [MOD ∏ p ∈ T, p] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p T hp ih =>
    have hpp := hT p (Finset.mem_insert_self _ _)
    have hTp (q : ℕ) (hq : q ∈ T) := hT q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hTp q hq)).mpr (fun he => hp (he.symm ▸ hq))
    rw [Finset.prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hc,
      Finset.forall_mem_insert, ih hTp]

theorem coprime_product {T : Finset ℕ} {v : ℕ} (hT : ∀ p ∈ T, p.Prime)
    (hv : ∀ p ∈ T, ¬ p ∣ v) : v.Coprime (∏ p ∈ T, p) :=
  Nat.Coprime.prod_right fun p hp => ((hT p hp).coprime_iff_not_dvd.mpr (hv p hp)).symm

end BPSW.MarkResidue

#check @BPSW.MarkResidue.inverse_class
#check @BPSW.MarkResidue.product_iff
#check @BPSW.MarkResidue.coprime_product
#print axioms BPSW.MarkResidue.inverse_class
#print axioms BPSW.MarkResidue.product_iff
#print axioms BPSW.MarkResidue.coprime_product
