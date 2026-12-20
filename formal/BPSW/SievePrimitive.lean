import BPSW.SieveFourier
import Mathlib.NumberTheory.DirichletCharacter.Basic

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.SieveFourier

namespace BPSW.SievePrimitive

abbrev Packet := Σ n : ℕ, DirichletCharacter ℂ n

noncomputable def sum (T : Finset ℕ) (w : ℕ → ℝ) (i : Packet) :=
  ∑ a ∈ T, (w a : ℂ) * i.2 (a : ZMod i.1)

variable {M : ℕ} {V : Type*} [CommGroup V] (π : (ZMod M)ˣ →* V)

noncomputable def lift (χ : Dual V) : DirichletCharacter ℂ M :=
  let f : (ZMod M)ˣ →* ℂ := {
    toFun := fun x => χ (Additive.ofMul (π x))
    map_one' := by simp
    map_mul' := fun x y => by rw [map_mul]; exact χ.map_add_eq_mul _ _
  }
  MulChar.ofUnitHom f.toHomUnits

theorem unit (χ : Dual V) (x : (ZMod M)ˣ) :
    lift π χ x = χ (Additive.ofMul (π x)) := by simp [lift]

noncomputable def key (χ : Dual V) : Packet :=
  ⟨(lift π χ).conductor,(lift π χ).primitiveCharacter⟩

private noncomputable def restore (M : ℕ) (i : Packet) : DirichletCharacter ℂ M :=
  if h : i.1 ∣ M then DirichletCharacter.changeLevel h i.2 else 1

private theorem restore_key (χ : Dual V) : restore M (key π χ) = lift π χ := by
  simp only [restore,key,dif_pos (lift π χ).conductor_dvd_level]
  exact (lift π χ).changeLevel_primitiveCharacter

theorem injective (hs : Function.Surjective π) : Function.Injective (key π) := by
  intro χ ψ h
  have he : lift π χ = lift π ψ := by
    simpa only [restore_key] using congrArg (restore M) h
  apply DFunLike.ext
  intro y
  obtain ⟨x,hx⟩ := hs y.toMul
  have hxy : Additive.ofMul (π x) = y := congrArg Additive.ofMul hx
  rw [← hxy,← unit,← unit,he]

theorem valid [NeZero M] (hs : Function.Surjective π) (χ : Dual V) (hχ : χ ≠ 1) :
    1 < (key π χ).1 ∧ (key π χ).1 ∣ M ∧ (key π χ).2.IsPrimitive := by
  refine ⟨?_,(lift π χ).conductor_dvd_level,(lift π χ).primitiveCharacter_isPrimitive⟩
  have hp := Nat.pos_of_dvd_of_pos (lift π χ).conductor_dvd_level (NeZero.pos M)
  have hn : (lift π χ).conductor ≠ 1 := by
    intro he
    have hu : lift π χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he
    apply hχ
    apply DFunLike.ext
    intro y
    obtain ⟨x,hx⟩ := hs y.toMul
    have hxy : Additive.ofMul (π x) = y := congrArg Additive.ofMul hx
    rw [← hxy,← unit,hu]
    simp
  change 1 < (lift π χ).conductor
  omega

theorem eq_sum (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ → V)
    (hb : ∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a)
    (χ : Dual V) : raw T w b χ = sum T w (key π χ) := by
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : w a = 0
  · simp [h]
  obtain ⟨x,hx,hb'⟩ := hb a ha h
  have hc : IsCoprime (a : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime a M).mp (hx ▸ x.isUnit))
  have he := (lift π χ).primitiveCharacter_apply_of_isCoprime hc
  simp only [Int.cast_natCast] at he
  rw [← hb',← unit,hx]
  exact congrArg ((w a : ℂ) * ·) he.symm

end BPSW.SievePrimitive

#check @BPSW.SievePrimitive.unit
#check @BPSW.SievePrimitive.injective
#check @BPSW.SievePrimitive.valid
#check @BPSW.SievePrimitive.eq_sum
#print axioms BPSW.SievePrimitive.unit
#print axioms BPSW.SievePrimitive.injective
#print axioms BPSW.SievePrimitive.valid
#print axioms BPSW.SievePrimitive.eq_sum
