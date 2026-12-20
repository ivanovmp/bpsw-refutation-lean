import BPSW.LocalPrescription

set_option Elab.async false

namespace BPSW.MasterRestriction

open NegFifteenClass OldQuotient LocalPrescription

/-- Precomposition by a local embedding gives the restriction homomorphism
on characters. -/
noncomputable def restrictChar {W p : ℕ} (a : (ZMod p)ˣ →* (ZMod W)ˣ) :
    Char W →* Char p where
  toFun ν := pull a ν
  map_one' := by
    apply DFunLike.ext
    intro z
    rfl
  map_mul' _ _ := by
    apply DFunLike.ext
    intro z
    rfl

/-- At a retained position, the character on the master restricts to
the character on the corresponding axis of the original modulus. -/
theorem restrict_eq {ι : Type} {W Q : ℕ} (j : ι → ℕ)
    (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (i : ι)
    (h : left.comp (α (j i)) = axis ρ i) :
    restrictChar (α (j i)) (pull left ν) = localChar ρ i ν := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp (α (j i))) z.toMul)) =
    ν (Additive.ofMul (axis ρ i z.toMul))
  rw [h]

/-- At an absent position, the trivial composite embedding gives the
trivial restriction. -/
theorem restrict_one {W Q p : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (a : (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (h : left.comp a = 1) :
    restrictChar a (pull left ν) = 1 := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp a) z.toMul)) = 1
  rw [h]
  exact ν.map_zero_eq_one

/-- Evaluation on a product of the two projections splits into their
respective pullback evaluations. -/
theorem split_eval {W P Q : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (right : (ZMod P)ˣ →* (ZMod Q)ˣ) (ν : Char Q) (x : (ZMod W)ˣ) (y : (ZMod P)ˣ) :
    ν (Additive.ofMul (left x * right y)) =
      pull left ν (Additive.ofMul x) * pull right ν (Additive.ofMul y) :=
  ν.map_add_eq_mul (Additive.ofMul (left x)) (Additive.ofMul (right y))

end BPSW.MasterRestriction

#check @BPSW.MasterRestriction.restrictChar
#check @BPSW.MasterRestriction.restrict_eq
#check @BPSW.MasterRestriction.restrict_one
#check @BPSW.MasterRestriction.split_eval
#print axioms BPSW.MasterRestriction.restrict_eq
#print axioms BPSW.MasterRestriction.restrict_one
#print axioms BPSW.MasterRestriction.split_eval
