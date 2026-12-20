import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Complex.Basic

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.SieveCross

/-- The product with a quadratic character descends from the common
multiple and is nonprincipal when the primitive characters differ. -/
theorem cross {m n : ℕ} [NeZero m] [NeZero n]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (h2 : χ^2 = 1)
    (hne : (⟨m,χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨n,ψ⟩) :
    ∃ ξ : DirichletCharacter ℂ (m*n), ξ ≠ 1 ∧
      ∀ k : ℕ, ξ (k : ZMod (m*n)) = χ (k : ZMod m) * ψ (k : ZMod n) := by
  letI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let dm : m ∣ m*n := dvd_mul_right m n
  let dn : n ∣ m*n := dvd_mul_left n m
  let F : DirichletCharacter ℂ (m*n) := DirichletCharacter.changeLevel dm χ
  let G : DirichletCharacter ℂ (m*n) := DirichletCharacter.changeLevel dn ψ
  refine ⟨F * G, ?_, ?_⟩
  · intro h
    have hF2 : F * F = 1 := by
      change DirichletCharacter.changeLevel dm χ * DirichletCharacter.changeLevel dm χ = 1
      rw [← map_mul, ← pow_two, h2, map_one]
    have hFG : F = G := mul_left_cancel (hF2.trans h.symm)
    have hF : F.conductor = m := (χ.conductor_changeLevel dm).trans hχ
    have hG : G.conductor = n := (ψ.conductor_changeLevel dn).trans hψ
    have hm : m = n := hF.symm.trans ((congrArg DirichletCharacter.conductor hFG).trans hG)
    subst n
    have hEq : DirichletCharacter.changeLevel (dvd_mul_right m m) χ =
        DirichletCharacter.changeLevel (dvd_mul_right m m) ψ := hFG
    have hsame := DirichletCharacter.changeLevel_injective (dvd_mul_right m m) hEq
    exact hne (congrArg (fun ω : DirichletCharacter ℂ m =>
      (⟨m,ω⟩ : Σ r : ℕ, DirichletCharacter ℂ r)) hsame)
  · intro k
    by_cases hk : IsUnit (k : ZMod (m*n))
    · have hCoprime : IsCoprime (k : ℤ) ((m*n : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp hk)
      have hFk : F (k : ZMod (m*n)) = χ (k : ZMod m) := by
        simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' dm hCoprime
      have hGk : G (k : ZMod (m*n)) = ψ (k : ZMod n) := by
        simpa only [Int.cast_natCast] using ψ.changeLevel_eq_cast_of_dvd' dn hCoprime
      rw [MulChar.mul_apply, hFk, hGk]
    · rw [(F * G).map_nonunit hk]
      by_cases hkm : k.Coprime m
      · have hkn : ¬k.Coprime n := fun h =>
          hk ((ZMod.isUnit_iff_coprime _ _).mpr (hkm.mul_right h))
        rw [ψ.map_nonunit (fun h => hkn ((ZMod.isUnit_iff_coprime _ _).mp h)), mul_zero]
      · rw [χ.map_nonunit (fun h => hkm ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]

end BPSW.SieveCross

#check @BPSW.SieveCross.cross
#print axioms BPSW.SieveCross.cross
