import BPSW.MinorRoot
import BPSW.MinorLine
import Mathlib.RingTheory.Coprime.Lemmas

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open BPSW.MinorRoot
open BPSW.MinorLine (Vec dot)

namespace BPSW.MinorFrame

def act (g : Root) (z : Vec) : Vec :=
  (dot g.1 (c g) z, dot g.2.1 g.2.2 z)

def back (g : Root) (z : Vec) : Vec :=
  (g.2.2*z.1 - c g*z.2, -(g.2.1:ℤ)*z.1 + g.1*z.2)

def primitive (z : Vec) : Prop := z.1.natAbs.Coprime z.2.natAbs

private theorem primitive_iff_isCoprime (z : Vec) : primitive z ↔ IsCoprime z.1 z.2 := by
  rw [primitive, Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]

variable {U V : ℕ} {g : Root}

theorem act_back (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z : Vec) :
    act g (back g z) = z := by
  have he := MinorRoot.det hU hV hg
  apply Prod.ext
  · dsimp [act, back, dot]
    linear_combination z.1*he
  · dsimp [act, back, dot]
    linear_combination z.2*he

theorem back_act (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z : Vec) :
    back g (act g z) = z := by
  have he := MinorRoot.det hU hV hg
  apply Prod.ext
  · dsimp [act, back, dot]
    linear_combination z.1*he
  · dsimp [act, back, dot]
    linear_combination z.2*he

theorem det_act (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z w : Vec) :
    MinorLine.det (act g z) (act g w) = MinorLine.det z w := by
  have he := MinorRoot.det hU hV hg
  dsimp [MinorLine.det, act, dot]
  linear_combination (z.1*w.2-z.2*w.1)*he

theorem primitive_act (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z : Vec) :
    primitive (act g z) ↔ primitive z := by
  rw [primitive_iff_isCoprime, primitive_iff_isCoprime]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a*g.1+b*g.2.1, a*c g+b*g.2.2, ?_⟩
    dsimp [act, dot] at hab
    linear_combination hab
  · rintro ⟨a, b, hab⟩
    have he := back_act hU hV hg z
    have h₁ : (back g (act g z)).1 = z.1 := congrArg Prod.fst he
    have h₂ : (back g (act g z)).2 = z.2 := congrArg Prod.snd he
    dsimp [back] at h₁ h₂
    refine ⟨a*g.2.2-b*g.2.1, -a*c g+b*g.1, ?_⟩
    linear_combination hab + a*h₁ + b*h₂

theorem back_root (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) :
    back g ((g.1:ℤ), (g.2.1:ℤ)) = (1,0) := by
  have he := MinorRoot.det hU hV hg
  apply Prod.ext
  · dsimp [back]
    linear_combination he
  · dsimp [back]
    ring

end BPSW.MinorFrame

#check @BPSW.MinorFrame.act_back
#check @BPSW.MinorFrame.back_act
#check @BPSW.MinorFrame.det_act
#check @BPSW.MinorFrame.primitive_act
#check @BPSW.MinorFrame.back_root
#print axioms BPSW.MinorFrame.act_back
#print axioms BPSW.MinorFrame.back_act
#print axioms BPSW.MinorFrame.det_act
#print axioms BPSW.MinorFrame.primitive_act
#print axioms BPSW.MinorFrame.back_root
