import BPSW.BoxMass
import BPSW.BoxEstimate

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxRange BPSW.BoxEstimate

namespace BPSW.BoxDyadic

def bits (s m : ℕ) := 24*s*s*m
def smooth (s m : ℕ) := 24*s*m
def left (s m : ℕ) := (12*s-9)*m
def right (s m : ℕ) := m*(12*s-3)
def choices (s m : ℕ) := BoxMass.band (2^left s m) (2^right s m)
def X (s m : ℕ) := 2^bits s m
def T (s m : ℕ) := 2^smooth s m
def Y (s d m : ℕ) := 2^(bits s m/(2*d))
def Z (s d m : ℕ) := 2^(bits s m/d)
def z (s m : ℕ) := 2^(bits s m/40000)
def B (s m : ℕ) := 2^(bits s m/20)
def Q (s m : ℕ) := 2^(bits s m/50)
def D (s m : ℕ) := 2^(right s m * (2*s))

structure Parameters (s d : ℕ) : Prop where
  big : 100000 ≤ d
  wide : 2*d ≤ s
  grid : 40000 ∣ s
  exactD : d ∣ s

variable {s d m : ℕ} (p : Parameters s d)

include p

theorem lengths (m : ℕ) :
    smooth s m * s = bits s m ∧ bits s m/(2*d)*(2*d) = bits s m ∧
    bits s m/d*d = bits s m ∧ bits s m/40000*40000 = bits s m ∧
    bits s m/20*20 = bits s m ∧ bits s m/50*50 = bits s m := by
  have hh : 40000 ∣ bits s m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right p.grid _) _
  have hd : 2*d ∣ bits s m := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (mul_dvd_mul (by decide : 2 ∣ 24) p.exactD) _) _
  exact ⟨by unfold smooth bits; ring,Nat.div_mul_cancel hd,
    Nat.div_mul_cancel ((dvd_mul_left _ _).trans hd),Nat.div_mul_cancel hh,
    Nat.div_mul_cancel (dvd_trans (by decide : 20 ∣ 40000) hh),
    Nat.div_mul_cancel (dvd_trans (by decide : 50 ∣ 40000) hh)⟩

theorem widths (hm : 0 < m) :
    100 ≤ s ∧ 24 ≤ smooth s m ∧ s ≤ bits s m ∧
    left s m * (2*s) + smooth s m ≥ bits s m ∧
    bits s m < left s m * (4*s+1) ∧ bits s m/50 * 4 < left s m*s ∧
    right s m * (2*s)+m ≤ bits s m ∧ 3*m + left s m ≤ right s m ∧
    right s m ≤ smooth s m ∧ m ≤ left s m := by
  have hs : 100 ≤ s := by have := p.big; have := p.wide; omega
  have hh : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have he : left s m + 9*m = 12*s*m := by
    unfold left; rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hu : right s m + 3*m = 12*s*m := by
    unfold right; rw [mul_comm m,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have ha := congrArg (fun t => t*s) he
  have hb := congrArg (fun t => t*s) hu
  have hl : 100 * (s*m) ≤ s*s*m := by
    rw [mul_assoc s]; exact Nat.mul_le_mul_right _ hs
  have hk : s ≤ s*m := Nat.le_mul_of_pos_right _ hm
  have hf : bits s m / 50 * 50 ≤ bits s m := Nat.div_mul_le_self _ _
  unfold bits at hf
  unfold bits smooth
  refine ⟨hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem scale (hm : 0 < m) :
    smooth s m ≤ bits s m/(2*d) ∧ bits s m/(2*d) ≤ bits s m/d ∧
    bits s m/d ≤ bits s m/40000 ∧ bits s m/40000 < bits s m ∧
    bits s m/d + bits s m/40000 * 440 ≤ bits s m / 50 ∧
    bits s m/50 ≤ bits s m/20 := by
  obtain ⟨hl,_,_,_,_,_⟩ := lengths p m
  have hd := p.big
  have hs := p.wide
  have hb := (widths p hm).2.2.1
  have he : bits s m/d ≤ bits s m/100000 :=
    Nat.div_le_div_left hd (by omega)
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr
    ((Nat.mul_le_mul_left _ hs).trans hl.le),
    Nat.div_le_div_left (by omega) (by omega),?_,?_,?_,?_⟩ <;> omega

end BPSW.BoxDyadic

#check @BPSW.BoxDyadic.lengths
#check @BPSW.BoxDyadic.widths
#check @BPSW.BoxDyadic.scale
#print axioms BPSW.BoxDyadic.lengths
#print axioms BPSW.BoxDyadic.widths
#print axioms BPSW.BoxDyadic.scale
