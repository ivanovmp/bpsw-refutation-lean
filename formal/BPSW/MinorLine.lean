import BPSW.MinorProbe
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorLine


abbrev Vec := ℤ × ℤ
def dot (s d : ℤ) (z : Vec) := s*z.1 + d*z.2
def det (z w : Vec) := z.1*w.2-z.2*w.1

def Bad (z : Vec) (s d : ℤ) (j A B : ℕ) : Prop :=
  ∃ h : ℤ, h ≠ 0 ∧ (B:ℤ)*|h| ≤ (A:ℤ)*dot s d z ∧
    dot s d z ∣ z.1*h - (j:ℤ)*d ∧ dot s d z ∣ z.2*h + (j:ℤ)*s

variable {u c s d : ℤ} {z w : Vec} {x S : ℕ}

theorem pair (he : u*d-s*c=1) (z : Vec) (h j : ℤ) :
    dot s d z ∣ dot u c z*h-j ↔
    dot s d z ∣ z.1*h-j*d ∧ dot s d z ∣ z.2*h+j*s := by
  unfold dot
  constructor
  · rintro ⟨t,ht⟩
    constructor
    · use d*t - c*h
      linear_combination d*ht - z.1*h*he
    use u*h - s*t
    linear_combination -s*ht - z.2*h*he
  rintro ⟨⟨t,ht⟩,⟨r,hr⟩⟩
  use u*t + c*r
  linear_combination u*ht + c*hr + j*he

theorem physical (he : u*d-s*c=1) (hx : dot u c z = x) (hS : dot s d z = S)
    (j A B : ℕ) : MinorProbe.Bad j A B x S ↔ Bad z s d j A B := by
  unfold MinorProbe.Bad Bad
  apply exists_congr
  intro h
  rw [← pair he, hx,hS,Int.modEq_iff_dvd,← neg_sub,Int.dvd_neg]
  have hh : B*h.natAbs ≤ A*S ↔ (B:ℤ)*|h| ≤ (A:ℤ)*S := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Iff.rfl
  rw [hh]

theorem companion (he : det z w = 1) (s d h j : ℤ) :
    (dot s d z ∣ z.1*h-j*d ∧ dot s d z ∣ z.2*h+j*s) ↔
      dot s d z ∣ h-j*dot s d w := by
  unfold dot
  unfold det at he
  constructor
  · rintro ⟨⟨t,ht⟩,⟨r,hr⟩⟩
    use w.2*t-w.1*r
    linear_combination w.2*ht-w.1*hr-h*he
  rintro ⟨t,ht⟩
  constructor
  · use z.1*t+j*w.1
    linear_combination z.1*ht+j*d*he
  use z.2*t+j*w.2
  linear_combination z.2*ht-j*s*he

theorem bezout (he : u*d-s*c=1) (hw : det z w = 1) :
    dot u c z * dot s d w - dot u c w * dot s d z = 1 := by
  unfold det at hw
  unfold dot
  linear_combination (z.1*w.2-z.2*w.1)*he+hw

theorem linear (he : u*d-s*c=1) (hw : det z w = 1) {j : ℕ} (hj : 0 < j)
    (hs : (j:ℤ) < dot s d z) (A B : ℕ) :
    Bad z s d j A B ↔ ∃ m : ℤ,
      (B:ℤ)*|(j:ℤ)*dot s d w - m*dot s d z| ≤ (A:ℤ)*dot s d z := by
  constructor
  · rintro ⟨h,_,hb,h1,h2⟩
    obtain ⟨m,hm⟩ := (companion hw _ _ _ _).mp ⟨h1,h2⟩
    use -m
    rw [show (j:ℤ)*dot s d w - -m*dot s d z = h by linarith]
    exact hb
  rintro ⟨m,hm⟩
  refine ⟨(j:ℤ)*dot s d w - m*dot s d z,?_,hm,(companion hw _ _ _ _).mpr ?_⟩
  · intro hn
    have hd : dot s d z ∣ (j:ℤ) := by
      use m*dot u c z - (j:ℤ)*dot u c w
      linear_combination dot u c z * hn - (j:ℤ) * (bezout he hw)
    exact hs.not_ge (Int.le_of_dvd (by exact_mod_cast hj) hd)
  use -m
  ring

end BPSW.MinorLine

#check @BPSW.MinorLine.pair
#check @BPSW.MinorLine.physical
#check @BPSW.MinorLine.companion
#check @BPSW.MinorLine.bezout
#check @BPSW.MinorLine.linear
#print axioms BPSW.MinorLine.pair
#print axioms BPSW.MinorLine.physical
#print axioms BPSW.MinorLine.companion
#print axioms BPSW.MinorLine.bezout
#print axioms BPSW.MinorLine.linear
