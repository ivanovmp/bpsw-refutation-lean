import BPSW.WordPad
import Mathlib.Analysis.Real.Sqrt

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.MixResidue

private theorem modEq_modulus (S : Finset ℕ) (hS : Primes S) {a b : ℕ}
    (h : ∀ p ∈ S, a ≡ b [MOD p]) : a ≡ b [MOD modulus S] := by
  induction S using Finset.induction_on with
  | empty => simpa only [modulus, Finset.prod_empty] using (Nat.modEq_one (a := a) (b := b))
  | @insert p S hp ih =>
    have hPrime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hPrimes : Primes S := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hCoprime : p.Coprime (modulus S) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hPrime (hPrimes q hq)).mpr (fun he => hp (he.symm ▸ hq))
    have hProd : modulus (insert p S) = p * modulus S := Finset.prod_insert hp
    rw [hProd]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hCoprime).mp
      ⟨h p (Finset.mem_insert_self p S), ih hPrimes (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

/-- Each recorded sign pattern specifies one residue modulo the product.
The quotient by that product distinguishes elements with equal patterns. -/
theorem card_le (T : Finset ℕ) (Y : ℕ) (hY : ∀ b ∈ T, b ≤ Y) (S : Finset ℕ)
    (hS : Primes S)
    (hsign : ∀ b ∈ T, ∀ p ∈ S, (b : ZMod p) = 1 ∨ (b : ZMod p) = -1) :
    T.card ≤ 2 ^ S.card * (Y / modulus S + 1) := by
  let sign (b : ℕ) (p : S) : Bool := if (b : ZMod p.val) = 1 then true else false
  let f (b : ℕ) : (S → Bool) × ℕ := (sign b, b / modulus S)
  have hResidue (b : ℕ) (hb : b ∈ T) (p : S) :
      (b : ZMod p.val) = if sign b p then 1 else -1 := by
    by_cases h : (b : ZMod p.val) = 1
    · simp [sign, h]
    · simpa [sign, h] using (hsign b hb p.val p.property).resolve_left h
  have hf : Set.InjOn f (↑T : Set ℕ) := by
    intro a ha b hb heq
    have hSign : sign a = sign b := congrArg Prod.fst heq
    have hQuot : a / modulus S = b / modulus S := congrArg Prod.snd heq
    have hMod : a ≡ b [MOD modulus S] := by
      apply modEq_modulus S hS
      intro p hp
      apply (ZMod.natCast_eq_natCast_iff a b p).mp
      rw [hResidue a ha ⟨p, hp⟩, hResidue b hb ⟨p, hp⟩, hSign]
    calc
      a = a % modulus S + modulus S * (a / modulus S) := (Nat.mod_add_div a _).symm
      _ = b % modulus S + modulus S * (b / modulus S) := by
        rw [show a % modulus S = b % modulus S from hMod, hQuot]
      _ = b := Nat.mod_add_div b _
  have hBound : Set.MapsTo f (↑T : Set ℕ)
      (↑((Finset.univ : Finset (S → Bool)).product (Finset.range (Y / modulus S + 1))) :
        Set ((S → Bool) × ℕ)) := by
    intro b hb
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (hY b hb)))⟩
  calc
    _ ≤ ((Finset.univ : Finset (S → Bool)).product (Finset.range (Y / modulus S + 1))).card :=
      Finset.card_le_card_of_injOn f hBound hf
    _ = _ := by
      rw [Finset.product_eq_sprod, Finset.card_product,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_range]

/-- On moduli at most Y² the quotient bound implies a square-root bound. -/
theorem card_le_sqrt (T : Finset ℕ) (Y : ℕ) (hY : ∀ b ∈ T, b ≤ Y) (S : Finset ℕ)
    (hS : Primes S)
    (hsign : ∀ b ∈ T, ∀ p ∈ S, (b : ZMod p) = 1 ∨ (b : ZMod p) = -1)
    (hD : modulus S ≤ Y ^ 2) :
    (T.card : ℝ) ≤ 2 ^ S.card * (2 * Y / Real.sqrt (modulus S)) := by
  have hPos : 0 < modulus S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hOne : (1 : ℝ) ≤ (modulus S : ℝ) := by
    exact_mod_cast hPos
  have hReal : (0 : ℝ) < (modulus S : ℝ) := zero_lt_one.trans_le hOne
  have hSqrt : 0 < Real.sqrt (modulus S) := Real.sqrt_pos.2 hReal
  have hSqrtD : Real.sqrt (modulus S) ≤ (modulus S : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hOne)
  have hSqrtY : Real.sqrt (modulus S) ≤ (Y : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hD⟩
  have hQuot : ((Y / modulus S : ℕ) : ℝ) ≤ (Y : ℝ) / (modulus S : ℝ) := by
    apply (le_div_iff₀ hReal).mpr
    exact_mod_cast Nat.div_mul_le_self Y (modulus S)
  have hNat : (T.card : ℝ) ≤ (2 : ℝ) ^ S.card * (((Y / modulus S : ℕ) : ℝ) + 1) := by
    exact_mod_cast card_le T Y hY S hS hsign
  refine hNat.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ (Y : ℝ) / Real.sqrt (modulus S) + (Y : ℝ) / Real.sqrt (modulus S) :=
      add_le_add (hQuot.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hSqrt hSqrtD))
        ((one_le_div hSqrt).mpr hSqrtY)
    _ = _ := by ring

end BPSW.MixResidue

#check @BPSW.MixResidue.card_le
#check @BPSW.MixResidue.card_le_sqrt
#print axioms BPSW.MixResidue.card_le
#print axioms BPSW.MixResidue.card_le_sqrt
