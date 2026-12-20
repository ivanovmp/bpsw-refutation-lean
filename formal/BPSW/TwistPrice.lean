import BPSW.TwistRange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistPrice


open BPSW.TwistRange
noncomputable def width (D b : ℕ) := (D:ℝ) * Real.log b / b
noncomputable def scale (D b : ℕ) := 2000*width D b
noncomputable def fee (b : ℕ) := 4*Real.log b
noncomputable def radius (D b : ℕ) := 400*scale D b*fee b

variable {D b : ℕ}

theorem size (hd : 1 ≤ D) (hb : 2 ≤ b) (hl : 2 ≤ Real.log b) :
    0 < width D b ∧ 101*scale D b < radius D b ∧
    (radius D b)⁻¹ ≤ (b:ℝ) ∧ 8*fee b/(16*(scale D b/2000)) ≤ 2*b ∧
    2*(b:ℝ)^2 ≤ scale D b/2000*Real.exp (fee b) := by
  have hB : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hp : (0:ℝ) < b := by linarith
  have hu : Real.log b ≤ D * Real.log b :=
    le_mul_of_one_le_left (by linarith) hD
  have hw : 0 < width D b := div_pos (by linarith) hp
  have hw' : width D b * b = D * Real.log b := div_mul_cancel₀ _ hp.ne'
  have hk : 8 ≤ fee b := by unfold fee; linarith
  have ha : 0 < scale D b := by unfold scale; positivity
  have hr : 101*scale D b < radius D b := by
    unfold radius
    linarith only [mul_le_mul_of_nonneg_left hk ha.le,ha]
  refine ⟨hw,hr,?_,?_,?_⟩
  · rw [← one_div,div_le_iff₀ (by linarith : 0 < radius D b)]
    unfold scale at hr
    linarith only [mul_lt_mul_of_pos_left hr hp,hw',hu,hl]
  · rw [div_le_iff₀ (by positivity)]
    unfold scale fee
    linarith only [hw',hu]
  · have he : Real.exp (fee b) = (b:ℝ)^4 := by
      unfold fee
      rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
    rw [he]
    unfold scale
    have h3 : (b:ℝ)^2 ≤ (b:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [h3,mul_le_mul_of_nonneg_right
      (show 2 ≤ width D b * b by linarith only [hl,hu,hw']) (by positivity : 0 ≤ (b:ℝ)^3)]

theorem disk (hd : 1 ≤ D) (hb : 2 ≤ b) (hl : 2 ≤ Real.log b)
    (ha : SievePage.Small (scale D b)) (hi : SievePage.Small (scale D b/2000)) :
    Params (scale D b) (radius D b) (fee b) ((b:ℝ)^2) := by
  obtain ⟨_,hr,_,_,he⟩ := size hd hb hl
  have hp := ha.pos
  have hR : 0 < radius D b := by linarith
  have hk : 0 < fee b := by unfold fee; linarith
  refine ⟨ha,hi,hR,hk,by linarith,?_,he⟩
  rw [← mul_div_assoc,div_le_iff₀ hR]
  unfold radius
  exact le_of_eq (by ring)

theorem tiny {R A : ℝ} (ha : 0 < A) (hb : 25 < A^2*b) (hr : R^2*b ≤ 1) :
    5*R < A := by
  by_contra! h
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h 2) (Nat.cast_nonneg (α := ℝ) b)
  linarith only [he,hb,hr]

end BPSW.TwistPrice

#check @BPSW.TwistPrice.size
#check @BPSW.TwistPrice.disk
#check @BPSW.TwistPrice.tiny
#print axioms BPSW.TwistPrice.size
#print axioms BPSW.TwistPrice.disk
#print axioms BPSW.TwistPrice.tiny
