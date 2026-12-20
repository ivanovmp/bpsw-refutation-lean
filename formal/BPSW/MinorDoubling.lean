import BPSW.MinorAction

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDoubling


open BPSW.MinorAction
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {w C : ℝ} {f g : α → ℂ}

theorem iterate (h : MinorAction.Symm E K) (hw : 0 ≤ w) (hc : 0 < C)
    (hf : energy E w f ≤ C) (j : ℕ) :
    energy E w (act E K f)^(2^j)*C ≤ C^(2^j)*energy E w ((act E K)^[2^j] f) := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    let q := 2^j
    have hh := (double h hw f q).trans
      (mul_le_mul_of_nonneg_right hf (nonneg hw _ _))
    rw [pow_succ',mul_comm 2 (2^j),pow_mul,pow_mul,mul_comm (2^j) 2]
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      _ = ((energy E w (act E K f))^q*C)^2 := by rw [mul_pow]; ring
      _ ≤ (C^q*energy E w ((act E K)^[q] f))^2 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg (nonneg hw _ _) _) hc.le) ih _
      _ = (C^q)^2*energy E w ((act E K)^[q] f)^2 := mul_pow _ _ _
      _ ≤ (C^q)^2*(C*energy E w ((act E K)^[2*q] f)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by dsimp [q]; ring

theorem bound (h : MinorAction.Symm E K) (hw : 0 ≤ w) (hc : 0 < C)
    (hf : energy E w f ≤ C) (hg : energy E w g ≤ C) (j : ℕ) :
    ‖form E w f (act E K g)‖^(2*2^j)*C ≤ C^(2*2^j)*energy E w ((act E K)^[2^j] f) := by
  let q := 2^j
  have hh := (cs hw E (act E K f) g).trans
    (mul_le_mul_of_nonneg_left hg (nonneg hw _ _))
  rw [← move h,pow_mul]
  calc
    _ ≤ (energy E w (act E K f)*C)^q*C :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hh _) hc.le
    _ = C^q*(energy E w (act E K f)^q*C) := by rw [mul_pow]; ring
    _ ≤ C^q*(C^q*energy E w ((act E K)^[q] f)) :=
      mul_le_mul_of_nonneg_left (iterate h hw hc hf j) (pow_nonneg hc.le _)
    _ = _ := by rw [← mul_assoc,← pow_add,← two_mul]

end BPSW.MinorDoubling

#check @BPSW.MinorDoubling.iterate
#check @BPSW.MinorDoubling.bound
#print axioms BPSW.MinorDoubling.iterate
#print axioms BPSW.MinorDoubling.bound
