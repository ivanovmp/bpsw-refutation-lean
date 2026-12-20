import BPSW.TwistInterior
import BPSW.TwistBand

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistStrip


open DirichletCharacter BPSW.SieveZero BPSW.TwistRange BPSW.TwistZero Metric

variable {U q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T ε : ℝ} {z : ℂ}

theorem close {δ : ℝ} (hd : 0 < δ) (hz : |z.re-1| ≤ 2*δ) :
    z ∈ closedBall (center δ+z.im*Complex.I) (16*δ/4) := by
  have he : z-(center δ+z.im*Complex.I) = (↑(z.re-1-δ):ℂ) := by
    apply Complex.ext <;> simp [center]
    ring
  rw [mem_closedBall_iff_norm,he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1,hd],by linarith only [(abs_le.mp hz).2,hd]⟩

def Free (U : ℕ) (a : ℝ) : Prop := ∀ i, ¬SievePage.Exceptional U (101*a) i

theorem bound (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hf : Free U a) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (hz : |z.re-1| ≤ 2*(a/2000)) (ht : |z.im| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |z.im|) :
    LFunction χ z ≠ 0 ∧ ‖LFunction χ z‖ ≤ M ∧
      ‖logDeriv (LFunction χ) z‖ ≤ 8*K/(16*(a/2000)) := by
  have hp (hn : χ ≠ 1) : ¬Near (LFunction χ) (101*a) := by
    have hu : 1 < q := by
      have hq' := NeZero.pos q
      have hh : q ≠ 1 := fun h => hn (eq_one_iff_conductor_eq_one.mpr (hχ.trans h))
      omega
    exact fun h => hf ⟨q,χ⟩ ⟨hu,hq,hχ,inferInstance,h⟩
  obtain ⟨hd,hw⟩ := TwistBand.window p g hr he hq hχ ht hc hp
  have hδ := p.inner.pos
  have hl := close hδ hz
  have hi := closedBall_subset_ball (show 16*(a/2000)/4 < 16*(a/2000) by linarith) hl
  refine ⟨(hw z hi).1,g q hq χ hχ z ?_ ?_ ?_,
    TwistInterior.bound (by positivity) p.hk hd (fun w h => (hw w h).1)
      (fun w h => (hw w h).2) hl⟩
  · linarith only [hz,p.gap,p.small.pos]
  · linarith only [ht,p.hr,abs_nonneg z.im]
  · refine hc.imp_right fun h => ?_
    have he' := Complex.abs_im_le_norm (z-1)
    rw [Complex.sub_im,Complex.one_im,sub_zero] at he'
    linarith only [he',h,p.hr]

end BPSW.TwistStrip

#check @BPSW.TwistStrip.close
#check @BPSW.TwistStrip.bound
#print axioms BPSW.TwistStrip.close
#print axioms BPSW.TwistStrip.bound
