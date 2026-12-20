import BPSW.TwistZero

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistBand


open DirichletCharacter BPSW.SieveZero BPSW.TwistDisk BPSW.TwistRange BPSW.TwistZero Metric

variable {U q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T t ε : ℝ}

theorem zeroFree (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |t|)
    (hpage : χ ≠ 1 → ¬Near (LFunction χ) (101*a)) :
    ¬Near (shift (LFunction χ) t) a := by
  rcases le_or_gt a |t| with h | h
  · exact TwistZero.exclude p g hr he hq hχ ht h hc
  have hn := hc.resolve_right (by linarith only [p.small.pos,p.gap,h])
  rintro ⟨z,hz,h0⟩
  apply hpage hn
  refine ⟨z+t*Complex.I,mem_closedBall.mpr ?_,h0⟩
  have hd : dist (z+t*Complex.I) z = |t| := by
    simp [dist_eq_norm]
  exact (dist_triangle _ z _).trans (by linarith only [hd,h,mem_closedBall.mp hz])

theorem window (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |t|)
    (hpage : χ ≠ 1 → ¬Near (LFunction χ) (101*a)) :
    let δ := a/2000
    let c := center δ + t*Complex.I
    DifferentiableOn ℂ (LFunction χ) (ball c (16*δ)) ∧
    ∀ z ∈ ball c (16*δ), LFunction χ z ≠ 0 ∧
      ‖LFunction χ z‖ ≤ Real.exp K * ‖LFunction χ c‖ := by
  intro δ c
  have hd : 0 < δ := p.inner.pos
  have hd' : 16*δ ≤ R := by unfold δ; linarith only [p.gap,p.small.pos]
  have hi (z : ℂ) (hz : z ∈ ball c (16*δ)) :
      |z.re-1| ≤ 4*R ∧ |z.im| ≤ 2*T+3*R ∧ (χ ≠ 1 ∨ R ≤ ‖z-1‖) := by
    obtain ⟨h₁,h₂,h₃⟩ := sides hd (by linarith : δ ≤ R)
      (by linarith only [ht,abs_nonneg t] : |t| ≤ 2*T)
      (show z ∈ closedBall c (3*R) from mem_closedBall.mpr ((mem_ball.mp hz).le.trans
        (by linarith only [hd',p.hr])))
    exact ⟨h₁,h₂,hc.imp_right (by intro h; linarith)⟩
  constructor
  · intro z hz
    refine (differentiableAt_LFunction χ z ?_).differentiableWithinAt
    rcases (hi z hz).2.2 with h | h
    · exact Or.inr h
    · left
      exact sub_ne_zero.mp (norm_pos_iff.mp (p.hr.trans_le h))
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := hi z hz
  refine ⟨?_,(g q hq χ hχ z h₁ h₂ h₃).trans (ratio χ p.inner p.fee t)⟩
  intro h0
  apply zeroFree p g hr he hq hχ ht hc hpage
  refine ⟨z-t*Complex.I,mem_closedBall.mpr ?_,by unfold shift; rwa [sub_add_cancel]⟩
  have hh : dist (z-t*Complex.I) (center δ) = dist z c := by
    unfold c
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    ring
  refine (dist_triangle _ (center δ) _).trans ?_
  rw [hh,dist_one hd]
  have hδ : a = 2000*δ := by unfold δ; ring
  linarith only [mem_ball.mp hz,hδ,hd]

end BPSW.TwistBand

#check @BPSW.TwistBand.zeroFree
#check @BPSW.TwistBand.window
#print axioms BPSW.TwistBand.zeroFree
#print axioms BPSW.TwistBand.window
