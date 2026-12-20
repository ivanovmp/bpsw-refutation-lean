import Mathlib.Data.ZMod.Basic

/-!
The arithmetic component tests of BPSW. The strong tests use their original
disjunctions; the corresponding weak conditions are not included by definition.
The common input guards and the first Selfridge parameter belong to the wrapper.
-/

namespace BPSW

/-- The Lucas sequence U, with its defining second order recurrence. -/
def lucasU {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- The Lucas sequence V, independently defined by the same recurrence. -/
def lucasV {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

@[simp] theorem lucasU_zero {R : Type*} [CommRing R] (P Q : R) :
    lucasU P Q 0 = 0 := rfl

@[simp] theorem lucasU_one {R : Type*} [CommRing R] (P Q : R) :
    lucasU P Q 1 = 1 := rfl

theorem lucasU_step {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl

@[simp] theorem lucasV_zero {R : Type*} [CommRing R] (P Q : R) :
    lucasV P Q 0 = 2 := rfl

@[simp] theorem lucasV_one {R : Type*} [CommRing R] (P Q : R) :
    lucasV P Q 1 = P := rfl

theorem lucasV_step {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl

def Fermat2 (n : ℕ) : Prop := (2 : ZMod n) ^ (n - 1) = 1

def StrongMR2 (n : ℕ) : Prop :=
  ∃ s d : ℕ, n - 1 = 2 ^ s * d ∧ Odd d ∧
    ((2 : ZMod n) ^ d = 1 ∨
      ∃ r : ℕ, r < s ∧ (2 : ZMod n) ^ (2 ^ r * d) = -1)

def OrdinaryLucas (n : ℕ) (P Q : ZMod n) : Prop :=
  lucasU P Q (n + 1) = 0

def StrongLucas (n : ℕ) (P Q : ZMod n) : Prop :=
  ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
    (lucasU P Q e = 0 ∨
      ∃ r : ℕ, r < t ∧ lucasV P Q (2 ^ r * e) = 0)

end BPSW
