import BPSW.MinorCompanion
import Mathlib.Data.Int.Interval

set_option Elab.async false

namespace BPSW.MinorFiniteProbe

open MinorCompanion (tau)
open MinorLine (Vec det dot)

def probe (z w : Vec) (j Q : ℕ) (r : ℝ) : Prop :=
  ∃ m ∈ Finset.Icc (-(2*(j:ℤ))-1) (3*(j:ℤ)+1),
    (Q:ℝ)*|(j:ℝ)*tau w r - (m:ℝ)*tau z r| ≤ tau z r

theorem count {j : ℕ} (hj : 0 < j) :
    (Finset.Icc (-(2*(j:ℤ))-1) (3*(j:ℤ)+1)).card ≤ 8*j := by
  rw [Int.card_Icc]
  omega

/-- Translate the integer probe to the bounded real predicate at the angle
of the lower row. -/
theorem bad_iff {z w : Vec} {u c s d : ℤ} {j Q : ℕ}
    (he : u*d-s*c = 1) (hs : 0 < s) (hw : det z w = 1)
    (hj : 0 < j) (hQ : 0 < Q) (hlo : (j:ℤ) < dot s d z)
    (hwl : -2*tau z ((d:ℝ)/s) ≤ tau w ((d:ℝ)/s))
    (hwu : tau w ((d:ℝ)/s) ≤ 3*tau z ((d:ℝ)/s)) :
    MinorLine.Bad z s d j 1 Q ↔ probe z w j Q ((d:ℝ)/s) := by
  let r : ℝ := (d:ℝ)/s
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hdot (p : Vec) : (dot s d p:ℝ) = (s:ℝ)*tau p r := by
    have heq : (s:ℝ)*(r*(p.2:ℝ)) = (d:ℝ)*p.2 := by
      rw [← mul_assoc]
      dsimp only [r]
      rw [mul_div_cancel₀ _ hs'.ne']
    rw [tau, mul_add, heq]
    simp only [dot, Int.cast_add, Int.cast_mul]
  have hz₀ : 0 < (dot s d z:ℝ) := by
    exact_mod_cast ((Int.natCast_nonneg j).trans_lt hlo)
  have hz' : 0 < tau z r := (mul_lt_mul_iff_right₀ hs').mp (by
    simpa only [mul_zero, ← hdot z] using hz₀)
  have hcast (m : ℤ) :
      (Q:ℤ)*|(j:ℤ)*dot s d w-m*dot s d z| ≤ (1:ℤ)*dot s d z ↔
        (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r := by
    calc
      _ ↔ (Q:ℝ)*|(j:ℝ)*(dot s d w:ℝ)-(m:ℝ)*(dot s d z:ℝ)| ≤ (dot s d z:ℝ) := by
        rw [one_mul]
        exact_mod_cast Iff.rfl
      _ ↔ (s:ℝ)*((Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r|) ≤ (s:ℝ)*tau z r := by
        rw [hdot w, hdot z, show (j:ℝ)*((s:ℝ)*tau w r)-(m:ℝ)*((s:ℝ)*tau z r) =
          (s:ℝ)*((j:ℝ)*tau w r-(m:ℝ)*tau z r) by ring]
        rw [abs_mul, abs_of_pos hs', mul_left_comm (Q:ℝ) (s:ℝ)]
      _ ↔ _ := mul_le_mul_iff_right₀ hs'
  change MinorLine.Bad z s d j 1 Q ↔ probe z w j Q r
  rw [MinorLine.linear he hw hj hlo 1 Q]
  constructor
  · rintro ⟨m, hm⟩
    have hm' := (hcast m).mp hm
    refine ⟨m, Finset.mem_Icc.mpr ?_, hm'⟩
    have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (Nat.succ_le_of_lt hQ)
    have hdiff : |(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r := by
      calc
        _ ≤ (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ₁
            (abs_nonneg ((j:ℝ)*tau w r-(m:ℝ)*tau z r))
        _ ≤ _ := hm'
    have hl := mul_le_mul_of_nonneg_left hwl (Nat.cast_nonneg (α := ℝ) j)
    have hu := mul_le_mul_of_nonneg_left hwu (Nat.cast_nonneg (α := ℝ) j)
    change (j:ℝ)*(-2*tau z r) ≤ (j:ℝ)*tau w r at hl
    change (j:ℝ)*tau w r ≤ (j:ℝ)*(3*tau z r) at hu
    have hleft : (-(2*(j:ℝ))-1)*tau z r ≤ (m:ℝ)*tau z r := by
      linarith only [hl, (abs_le.mp hdiff).2]
    have hright : (m:ℝ)*tau z r ≤ (3*(j:ℝ)+1)*tau z r := by
      linarith only [hu, (abs_le.mp hdiff).1]
    exact ⟨by exact_mod_cast (mul_le_mul_iff_left₀ hz').mp hleft,
      by exact_mod_cast (mul_le_mul_iff_left₀ hz').mp hright⟩
  · rintro ⟨m, _, hm⟩
    exact ⟨m, (hcast m).mpr hm⟩

end BPSW.MinorFiniteProbe

#check @BPSW.MinorFiniteProbe.count
#check @BPSW.MinorFiniteProbe.bad_iff
#print axioms BPSW.MinorFiniteProbe.count
#print axioms BPSW.MinorFiniteProbe.bad_iff
