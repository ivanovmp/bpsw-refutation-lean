import BPSW.SieveMask
import BPSW.SieveBalance
import BPSW.PrimitiveSupport

set_option Elab.async false
set_option maxHeartbeats 630000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask

namespace BPSW.SieveExceptional

variable {P q : ℕ} [NeZero P] [NeZero q]

theorem unique (hc : P.Coprime q) {x y : U (P*q)}
    (hp : ZMod.unitsMap (dvd_mul_right P q) x = ZMod.unitsMap (dvd_mul_right P q) y)
    (hq : ZMod.unitsMap (dvd_mul_left q P) x = ZMod.unitsMap (dvd_mul_left q P) y) :
    x = y := by
  let a := (x : ZMod (P*q)).val
  let b := (y : ZMod (P*q)).val
  have ha : (x : ZMod (P*q)) = a := (ZMod.natCast_zmod_val _).symm
  have hb : (y : ZMod (P*q)) = b := (ZMod.natCast_zmod_val _).symm
  have he (m : ℕ) (h : m ∣ P*q) (hh : ZMod.unitsMap h x = ZMod.unitsMap h y) :
      a ≡ b [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff a b m).mp
    rw [← reduce h _ ha,hh,reduce h _ hb]
  apply Units.ext
  rw [ha,hb,ZMod.natCast_eq_natCast_iff,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨he _ _ hp,he _ _ hq⟩

theorem component (hp : P.Prime) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ ψ : U P →* ℂ, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∀ x : U (P*q), ZMod.unitsMap (dvd_mul_left q P) x = 1 →
        χ x = ψ (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ := by
  choose f hf hg using fun y : U P => combine hc y⁻¹ 1
  have h1 : f 1 = 1 := unique hc (by rw [hf,inv_one,map_one]) (by rw [hg,map_one])
  have hm (x y) : f (x*y) = f x * f y :=
    unique hc (by rw [hf,map_mul,hf,hf,mul_inv]) (by rw [hg,map_mul,hg,hg,one_mul])
  let ψ : U P →* ℂ := {
    toFun := fun y => χ (f y)
    map_one' := by rw [h1,Units.val_one,map_one]
    map_mul' := fun x y => by rw [hm,Units.val_mul,map_mul]
  }
  have he (x : U (P*q)) (hx : ZMod.unitsMap (dvd_mul_left q P) x = 1) :
      χ x = ψ (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ := by
    change χ x = χ ↑(f _)
    rw [show f (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ = x from
      unique hc (by rw [hf,inv_inv]) (by rw [hg,hx])]
  refine ⟨ψ,?_,?_,he⟩
  · have hd : P ∣ P*q := dvd_mul_right _ _
    obtain ⟨x,hx,hne⟩ :=
      (PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses χ).mp hi P hp hd
    have hu : ZMod.unitsMap (dvd_mul_left q P) x = 1 := by
      have hh : P*q / P = q := Nat.mul_div_cancel_left _ hp.pos
      have heq : ∀ (m : ℕ) (hm : m ∣ P*q), m = q → ZMod.unitsMap hm x = 1 →
          ZMod.unitsMap (dvd_mul_left q P) x = 1 := by
        intro m hm hm'
        subst m
        exact id
      exact heq _ _ hh hx
    intro hh
    exact hne ((he x hu).trans (by rw [hh]; rfl))
  · apply DFunLike.ext
    intro y
    have hh := congrArg (fun ξ : DirichletCharacter ℂ (P*q) => ξ (f y)) hχ
    simpa [pow_two,ψ,MulChar.mul_apply] using hh

end BPSW.SieveExceptional

#check @BPSW.SieveExceptional.unique
#check @BPSW.SieveExceptional.component
#print axioms BPSW.SieveExceptional.unique
#print axioms BPSW.SieveExceptional.component
