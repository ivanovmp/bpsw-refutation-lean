import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

set_option Elab.async false

namespace BPSW.MinorBezout

theorem exists_completion {s d : ℤ} (h : IsCoprime s d) :
    ∃ u c : ℤ, u*d-s*c = 1 := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, -a, by linear_combination hab⟩

/-- The determinant of the two completions gives their relative shift. -/
theorem shift_eq {u c v b s d : ℤ}
    (hu : u*d-s*c = 1) (hv : v*d-s*b = 1) :
    v = u+(u*b-v*c)*s ∧ b = c+(u*b-v*c)*d := by
  constructor
  · linear_combination u*hv-v*hu
  · linear_combination c*hv-b*hu

theorem shift {u c v b s d : ℤ}
    (hu : u*d-s*c = 1) (hv : v*d-s*b = 1) :
    ∃ t : ℤ, v = u+t*s ∧ b = c+t*d :=
  ⟨u*b-v*c, shift_eq hu hv⟩

theorem coprime_iff (s d : ℕ) :
    s.Coprime d ↔ ∃ u c : ℤ, u*(d:ℤ)-(s:ℤ)*c = 1 := by
  constructor
  · intro h
    exact exists_completion h.isCoprime
  · rintro ⟨u, c, h⟩
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-c, u, by linear_combination h⟩

theorem modEq_iff (s d v : ℕ) :
    v*d ≡ 1 [MOD s] ↔ ∃ c : ℤ, (v:ℤ)*d-(s:ℤ)*c = 1 := by
  rw [← Int.natCast_modEq_iff, Nat.cast_mul, Nat.cast_one,
    Int.modEq_comm, Int.modEq_iff_add_fac]
  simp only [sub_eq_iff_eq_add]

end BPSW.MinorBezout

#check @BPSW.MinorBezout.exists_completion
#check @BPSW.MinorBezout.shift_eq
#check @BPSW.MinorBezout.shift
#check @BPSW.MinorBezout.coprime_iff
#check @BPSW.MinorBezout.modEq_iff
#print axioms BPSW.MinorBezout.exists_completion
#print axioms BPSW.MinorBezout.shift_eq
#print axioms BPSW.MinorBezout.shift
#print axioms BPSW.MinorBezout.coprime_iff
#print axioms BPSW.MinorBezout.modEq_iff
