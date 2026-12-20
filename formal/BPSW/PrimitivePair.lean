import BPSW.PeriodRemainder
import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option Elab.async false

open scoped BigOperators ComplexConjugate Classical

namespace BPSW.PrimitivePair

private theorem inv_eq_conj {m : ℕ} (f : DirichletCharacter ℂ m) (x : ZMod m) :
    f⁻¹ x = conj (f x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · apply Complex.inv_eq_conj
    rw [← hx.unit_spec]
    exact f.unit_norm_eq_one hx.unit
  · rw [f.map_nonunit hx, inv_zero, map_zero]

private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

/-- Distinct primitive conductors give zero cross-correlation over the
common period mn. At a nonunit of mn at least one original value vanishes. -/
theorem sum_full_eq_zero {m n : ℕ} [NeZero m] [NeZero n]
    (f : DirichletCharacter ℂ m) (g : DirichletCharacter ℂ n)
    (hf : f.IsPrimitive) (hg : g.IsPrimitive) (hne : m ≠ n) :
    (∑ i ∈ Finset.range (m * n), f (i : ZMod m) * conj (g (i : ZMod n))) = 0 := by
  letI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let dm : m ∣ m * n := dvd_mul_right m n
  let dn : n ∣ m * n := dvd_mul_left n m
  let F : DirichletCharacter ℂ (m * n) := DirichletCharacter.changeLevel dm f
  let G : DirichletCharacter ℂ (m * n) := DirichletCharacter.changeLevel dn g
  have hF : F.conductor = m := (f.conductor_changeLevel dm).trans hf
  have hG : G.conductor = n := (g.conductor_changeLevel dn).trans hg
  have hFG : F ≠ G := fun h => hne (hF.symm.trans ((congrArg DirichletCharacter.conductor h).trans hG))
  let w := F * G⁻¹
  have hSum : (∑ z : ZMod (m * n), w z) = 0 :=
    MulChar.sum_eq_zero_of_ne_one (fun h => hFG (mul_inv_eq_one.mp h))
  have hAt (i : ℕ) : f (i : ZMod m) * conj (g (i : ZMod n)) = w (i : ZMod (m * n)) := by
    by_cases hi : IsUnit (i : ZMod (m * n))
    · have hCoprime : IsCoprime (i : ℤ) ((m * n : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp hi)
      have hfi : F (i : ZMod (m * n)) = f (i : ZMod m) := by
        simpa only [Int.cast_natCast] using f.changeLevel_eq_cast_of_dvd' dm hCoprime
      have hgi : G (i : ZMod (m * n)) = g (i : ZMod n) := by
        simpa only [Int.cast_natCast] using g.changeLevel_eq_cast_of_dvd' dn hCoprime
      change _ = (F * G⁻¹) (i : ZMod (m * n))
      rw [MulChar.mul_apply, inv_eq_conj, hfi, hgi]
    · rw [w.map_nonunit hi]
      by_cases him : i.Coprime m
      · have hin : ¬ i.Coprime n := fun h =>
          hi ((ZMod.isUnit_iff_coprime _ _).mpr (him.mul_right h))
        rw [g.map_nonunit (fun h => hin ((ZMod.isUnit_iff_coprime _ _).mp h)), map_zero, mul_zero]
      · rw [f.map_nonunit (fun h => him ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]
  calc
    _ = ∑ i ∈ Finset.range (m * n), w (i : ZMod (m * n)) :=
      Finset.sum_congr rfl fun i _ => hAt i
    _ = ∑ z : ZMod (m * n), w z := sum_range_eq_sum_zmod _
    _ = _ := hSum

/-- The incomplete cross-correlation is bounded by the common period
for distinct primitive conductors. -/
theorem partial_le {m n : ℕ} [NeZero m] [NeZero n]
    (f : DirichletCharacter ℂ m) (g : DirichletCharacter ℂ n)
    (hf : f.IsPrimitive) (hg : g.IsPrimitive) (hne : m ≠ n) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f (i : ZMod m) * conj (g (i : ZMod n))‖ ≤ ((m * n : ℕ) : ℝ) := by
  refine PeriodRemainder.pair_le (fun i => f (i : ZMod m)) (fun i => g (i : ZMod n)) m n
    (NeZero.pos m) (NeZero.pos n) ?_ ?_ (sum_full_eq_zero f g hf hg hne)
    (fun i => f.norm_le_one _) (fun i => g.norm_le_one _) N
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]

end BPSW.PrimitivePair

#check @BPSW.PrimitivePair.sum_full_eq_zero
#check @BPSW.PrimitivePair.partial_le
#print axioms BPSW.PrimitivePair.sum_full_eq_zero
#print axioms BPSW.PrimitivePair.partial_le
