import BPSW.PrimitivePair
import Mathlib.NumberTheory.DirichletCharacter.Basic

set_option Elab.async false

namespace BPSW.PrimitiveSupport

/-- A character has full conductor exactly when each prime-removing reduction
has a kernel element on which the character is nontrivial. -/
theorem isPrimitive_iff_prime_kernel_witnesses {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) :
    χ.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m,
      ∃ u : (ZMod m)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hp) u = 1 ∧ χ u ≠ 1 := by
  constructor
  · intro hPrim p hPrime hp
    have hd : m / p ∣ m := Nat.div_dvd_of_dvd hp
    by_contra hNoWitness
    have hFactor : χ.FactorsThrough (m / p) := by
      apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
      intro u hu
      have hVal : χ u = 1 := by
        by_contra hNontrivial
        exact hNoWitness ⟨u, MonoidHom.mem_ker.mp hu, hNontrivial⟩
      apply MonoidHom.mem_ker.mpr
      exact Units.ext (by simpa only [MulChar.coe_toUnitHom, Units.val_one] using hVal)
    have hCond : χ.conductor ∣ m / p :=
      (χ.mem_conductorSet_iff_conductor_dvd hd).mp hFactor
    rw [show χ.conductor = m from hPrim] at hCond
    have hDivPos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hp) hPrime.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self (NeZero.pos m) hPrime.one_lt))
      (Nat.le_of_dvd hDivPos hCond)
  · intro hWitness
    by_contra hNotPrimitive
    obtain ⟨c, hc⟩ := χ.conductor_dvd_level
    have hcOne : c ≠ 1 := by
      intro h
      apply hNotPrimitive
      change χ.conductor = m
      simpa only [h, mul_one] using hc.symm
    obtain ⟨p, hPrime, a, ha⟩ := Nat.exists_prime_and_dvd hcOne
    have hm : m = (χ.conductor * a) * p := by
      refine hc.trans ?_
      rw [ha]
      ac_rfl
    have hp : p ∣ m := ⟨χ.conductor * a, hm.trans (Nat.mul_comm _ _)⟩
    have hQuot : m / p = χ.conductor * a := by
      calc
        m / p = ((χ.conductor * a) * p) / p := congrArg (· / p) hm
        _ = χ.conductor * a := Nat.mul_div_cancel _ hPrime.pos
    have hd : m / p ∣ m := Nat.div_dvd_of_dvd hp
    have hFactor : χ.FactorsThrough (m / p) :=
      χ.factorsThrough_conductor.mono χ ⟨a, hQuot⟩ hd
    obtain ⟨u, hu, hNontrivial⟩ := hWitness p hPrime hp
    have hUnit : χ.toUnitHom u = 1 := MonoidHom.mem_ker.mp
      ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hFactor
        (MonoidHom.mem_ker.mpr hu))
    apply hNontrivial
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hUnit

/-- Local unit witnesses at each prime divisor force a primitive character. -/
theorem isPrimitive_of_prime_kernel_witnesses {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m)
    (h : ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m,
      ∃ u : (ZMod m)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hp) u = 1 ∧ χ u ≠ 1) :
    χ.IsPrimitive :=
  (isPrimitive_iff_prime_kernel_witnesses χ).mpr h

end BPSW.PrimitiveSupport

#check @BPSW.PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses
#check @BPSW.PrimitiveSupport.isPrimitive_of_prime_kernel_witnesses
#print axioms BPSW.PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses
#print axioms BPSW.PrimitiveSupport.isPrimitive_of_prime_kernel_witnesses
