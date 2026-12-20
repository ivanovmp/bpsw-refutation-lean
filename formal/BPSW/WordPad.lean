import BPSW.WordTrim
import BPSW.LocalVector
import BPSW.MasterCrt

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.LocalPrescription

namespace BPSW.WordPad

variable {T : Finset ℕ}

/-- Decompose the character on the prime coordinates in T and extend it
by the trivial character at every other coordinate. -/
noncomputable def pad (hT : Primes T) (ν : NegFifteenClass.Char (modulus T)) : Word :=
  fun p => if hp : p ∈ T then localChar (split hT).symm ⟨p, hp⟩ ν else 1

theorem pad_on (hT : Primes T) (ν : NegFifteenClass.Char (modulus T)) {p : ℕ}
    (hp : p ∈ T) : pad hT ν p = localChar (split hT).symm ⟨p, hp⟩ ν :=
  dif_pos hp

theorem pad_off (hT : Primes T) (ν : NegFifteenClass.Char (modulus T)) {p : ℕ}
    (hp : p ∉ T) : pad hT ν p = 1 :=
  dif_neg hp

/-- Trivial coordinates contribute order one to the product. -/
theorem prod_order_eq_mass (hT : Primes T) (ν : NegFifteenClass.Char (modulus T))
    (I : Finset ℕ) (hTI : T ⊆ I) :
    (∏ p ∈ I, orderOf (pad hT ν p)) = NegFifteenSupport.mass (split hT).symm ν := by
  calc
    _ = ∏ p ∈ T, orderOf (pad hT ν p) := by
      symm
      exact Finset.prod_subset hTI fun p _ hp => by rw [pad_off hT ν hp, orderOf_one]
    _ = _ := by
      rw [← Finset.prod_coe_sort T (fun p => orderOf (pad hT ν p))]
      unfold NegFifteenSupport.mass
      apply Finset.prod_congr rfl
      intro p _
      rw [pad_on hT ν p.property]

/-- Evaluation of a character on CRT coordinates is the product of its
axis-character evaluations. -/
theorem prod_local_eval (hT : Primes T) (ν : NegFifteenClass.Char (modulus T))
    (y : (ZMod (modulus T))ˣ) :
    (∏ p : T, localChar (split hT).symm p ν
      (Additive.ofMul (split hT y p))) = ν (Additive.ofMul y) := by
  letI : DecidableEq T := Classical.decEq _
  let w := split hT y
  let f : (ZMod (modulus T))ˣ →* ℂ := ν.toMonoidHom
  calc
    _ = ∏ p : T, f ((split hT).symm (Pi.mulSingle p (w p))) := by
      exact Finset.prod_congr rfl fun _ _ => rfl
    _ = f ((split hT).symm (∏ p : T, Pi.mulSingle p (w p))) := by
      rw [map_prod, map_prod]
    _ = _ := by
      rw [Finset.univ_prod_mulSingle]
      exact congrArg f ((split hT).symm_apply_apply y)

/-- Residue representatives from a common integer give the original
character value, even when the product runs over a larger prime set. -/
theorem prod_eval (hT : Primes T) (ν : NegFifteenClass.Char (modulus T))
    (S : Finset ℕ) (hTS : T ⊆ S) (y : (ZMod (modulus T))ˣ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (n : ℕ) (hy : (y : ZMod (modulus T)) = n) (hu : ∀ p ∈ T, (u p : ZMod p) = n) :
    (∏ p ∈ S, pad hT ν p (Additive.ofMul (u p))) = ν (Additive.ofMul y) := by
  calc
    _ = ∏ p ∈ T, pad hT ν p (Additive.ofMul (u p)) := by
      symm
      exact Finset.prod_subset hTS fun p _ hp => by rw [pad_off hT ν hp, AddChar.one_apply]
    _ = ∏ p : T, localChar (split hT).symm p ν (Additive.ofMul (split hT y p)) := by
      rw [← Finset.prod_coe_sort T (fun p => pad hT ν p (Additive.ofMul (u p)))]
      apply Finset.prod_congr rfl
      intro p _
      have hUnit : u p.val = split hT y p :=
        Units.ext ((hu p.val p.property).trans (split_nat hT y n hy p).symm)
      rw [pad_on hT ν p.property, hUnit]
    _ = _ := prod_local_eval hT ν y

end BPSW.WordPad

#check @BPSW.WordPad.pad_off
#check @BPSW.WordPad.pad_on
#check @BPSW.WordPad.prod_order_eq_mass
#check @BPSW.WordPad.prod_local_eval
#check @BPSW.WordPad.prod_eval
#print axioms BPSW.WordPad.pad_off
#print axioms BPSW.WordPad.pad_on
#print axioms BPSW.WordPad.prod_order_eq_mass
#print axioms BPSW.WordPad.prod_local_eval
#print axioms BPSW.WordPad.prod_eval
