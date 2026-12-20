import BPSW.MasterTag
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterCrt

open LocalPrescription MasterTag

abbrev modulus (S : Finset ℕ) := ∏ p ∈ S, p
abbrev Factors (S : Finset ℕ) := ∀ p : ↥S, (ZMod p.val)ˣ
abbrev Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
variable {S : Finset ℕ}

private noncomputable def ringSplit (h : Primes S) :
    ZMod (modulus S) ≃+* ∀ p : ↥S, ZMod p.val := by
  let f := fun p : ↥S => p.val
  have he : modulus S = ∏ p : ↥S, f p := (Finset.prod_attach S id).symm
  have hc : Pairwise fun i j => (f i).Coprime (f j) := by
    intro i j hij
    exact (Nat.coprime_primes (h _ i.property) (h _ j.property)).mpr
      (fun heq => hij (Subtype.ext heq))
  exact (ZMod.ringEquivCongr he).trans (ZMod.prodEquivPi f hc)

noncomputable def split (h : Primes S) :
    (ZMod (modulus S))ˣ ≃* Factors S :=
  (Units.mapEquiv (ringSplit h).toMulEquiv).trans MulEquiv.piUnits

/-- The factor coordinates are the actual residues of the same integer. -/
theorem split_nat (h : Primes S) (x : (ZMod (modulus S))ˣ) (n : ℕ)
    (hx : (x : ZMod (modulus S)) = n) (p : ↥S) :
    (split h x p : ZMod p.val) = n := by
  change ringSplit h (x : ZMod (modulus S)) p = _
  rw [hx, map_natCast]
  rfl

noncomputable def includeAt (h : Primes S) (p : ℕ) :
    (ZMod p)ˣ →* (ZMod (modulus S))ˣ :=
  if hp : p ∈ S then axis (split h).symm ⟨p, hp⟩ else 1

theorem same (h : Primes S) (p : ↥S) (x : (ZMod p.val)ˣ) :
    split h (includeAt h p.val x) p = x := by
  simp [includeAt, p.property, axis]

theorem other (h : Primes S) (p : ℕ) (x : (ZMod p)ˣ) (q : ↥S)
    (hne : q.val ≠ p) :
    split h (includeAt h p x) q = 1 := by
  by_cases hp : p ∈ S
  · have hh : q ≠ (⟨p, hp⟩ : ↥S) := fun he => hne (congrArg Subtype.val he)
    simp [includeAt, hp, axis, hh]
  · simp [includeAt, hp]

end BPSW.MasterCrt
#check @BPSW.MasterCrt.split_nat
#print axioms BPSW.MasterCrt.split_nat
#check @BPSW.MasterCrt.same
#print axioms BPSW.MasterCrt.same
#check @BPSW.MasterCrt.other
#print axioms BPSW.MasterCrt.other
