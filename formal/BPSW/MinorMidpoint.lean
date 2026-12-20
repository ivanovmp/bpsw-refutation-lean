import BPSW.MinorCase
import BPSW.MinorEnvironment

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorMidpoint


open BPSW.MinorCase BPSW.MinorTarget BPSW.MinorPlace BPSW.MinorEnvironment
open BPSW.MinorTemplate BPSW.MinorArray BPSW.MinorPower

abbrev Point := ℕ × ℕ × ℕ
def grid (R : ℕ) : Finset Point :=
  Finset.Ico R (16*R) ×ˢ (Finset.Ico R (2*R) ×ˢ Finset.range R)

def res (d : Data) : ℕ := 2^(80*(n d.b)^2)
def H (d : Data) : ℕ := 2^d.i*2^d.y
abbrev Site (d : Data) := Place d.I d.P (width d.b+1)
abbrev Choice (d : Data) := Env d.I d.P

noncomputable def center (R a : ℕ) : ℝ := ((2*a+1:ℕ):ℝ) / (2*R:ℕ)
noncomputable def tau (z : MinorLine.Vec) (r : ℝ) := (z.1:ℝ)+r*z.2

def spatial (h f : ℕ) (z : MinorLine.Vec) (x y r : ℝ) :=
  let u := x*tau z r
  let v := y*tau z r
  1 ≤ u ∧ u ≤ 16 ∧ 1 < v ∧ v ≤ 2 ∧ (f:ℝ) < h*u ∧ h*u ≤ 2*f

def pass (d : Data) (t : Point) (a : Site d) :=
  spatial (H d) (total a.1) a.2 (center (res d) t.1)
    (center (res d) t.2.1) (center (res d) t.2.2) ∧
  MinorAngular.check 8000 d.b d.y ↑(2*res d:ℕ) ↑(2*t.2.2+1:ℕ) a.1 a.2

noncomputable def space (d : Data) (t : Point) : Finset (Site d) :=
  (base d.I d.P (width d.b+1) (Z d)).filter (pass d t)

noncomputable def active (d : Data) (g : Point × Choice d) : Finset (Site d) :=
  (space d g.1).filter fun a => observed a g.2

theorem card (R : ℕ) : ((grid R).card:ℝ) = 15*(R:ℝ)^3 := by
  simp only [grid,Finset.card_product,Nat.card_Ico,Finset.card_range,
    show 16*R-R = 15*R by omega, show 2*R-R = R by omega]
  push_cast
  ring

theorem inside {R a j : ℕ} (ha : a ∈ Finset.Ico (j*R) ((j+1)*R)) :
    (j:ℝ) < center R a ∧ center R a < j+1 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
  rw [Nat.succ_mul] at hu
  have hr : 0 < R := by omega
  have hp : (0:ℝ) < ↑(2*R:ℕ) := by positivity
  rw [center,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · exact_mod_cast (show j*(2*R) < 2*a+1 by rw [mul_left_comm]; omega)
  · exact_mod_cast (show 2*a+1 < (j+1)*(2*R) by rw [mul_left_comm (j+1) 2 R,Nat.succ_mul j R]; omega)

theorem sub (d : Data) (g : Point × Choice d) :
    active d g ⊆ base d.I d.P (width d.b+1) (Z d) :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

end BPSW.MinorMidpoint

#check @BPSW.MinorMidpoint.card
#check @BPSW.MinorMidpoint.inside
#check @BPSW.MinorMidpoint.sub
#print axioms BPSW.MinorMidpoint.card
#print axioms BPSW.MinorMidpoint.inside
#print axioms BPSW.MinorMidpoint.sub
