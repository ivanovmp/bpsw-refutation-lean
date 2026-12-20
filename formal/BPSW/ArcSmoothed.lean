import BPSW.ArcRowBound
import BPSW.ArcMajorError

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcSmoothed


open BPSW.ArcBox BPSW.ArcSmooth BPSW.ArcSpectrum BPSW.ArcGrid BPSW.ArcMajorError
open BPSW.ArcNode BPSW.ArcData BPSW.ArcError

variable {M m : ℕ} [NeZero M] {P : ℝ}

theorem energy (h : 2*m < M) (hm : 0 < m) (hP : 0 < P) (E : Finset Triple)
    (f : Triple → ℂ) (z : Triple → ℝ) {X : ℝ} (hX : 0 < X) (hPM : P*X ≤ M) (lam : ℝ) :
    ‖smoothed M m P E f z X lam‖ ≤ 7/(P*X) * ∑ k ∈ freq m, ‖signal P E f z k‖ ^ 2 := by
  let g : ZMod M → ℂ := ArcForm.spread E f (fun x => prob m P (z x))
  have he (j : ZMod M) : g j = smooth m P E f z j / (M:ℂ) := by
    simp only [g,ArcForm.spread,prob,Complex.ofReal_div,Complex.ofReal_natCast,smooth,
      Finset.sum_div,mul_div_assoc]
  have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  refine (ArcRowBound.bound hP hX hPM lam g).trans ?_
  simp only [he,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (ArcSpectrum.bound hm h hP E f z) (by positivity : 0 ≤ 7/(P*X)))
  field_simp

theorem bound {G q b X Y W : ℕ} [NeZero G] [NeZero q]
    {A S T : Finset ℕ} {D B : ℕ → ℝ} (c : ℕ) (r : ℤ)
    (d : Cell b X Y W A S T D B) (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P)
    (hPM : P*W ≤ (M:ℝ)) (hq : q ∣ G) :
    ‖node Y (box A S T) D B (ArcLift.addr G ((q,c),r))‖ ≤
      error b Y W (mu P M) ((Y:ℝ)*r/G) +
        7/(P*W) * ∑ k ∈ freq m,
          ‖signal P (box A S T) (coeff G q c r D B) (logPt Y W) k‖ ^ 2 := by
  rw [identity d.hY d.hl hq c r D B _ (fun x hx => (valid d x hx).1)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (ArcMajorError.bound c r d hm hM hp _)
    (energy (by omega : 2*m < M) hm (by linarith : 0 < P) _ _ _ (Nat.cast_pos.mpr d.hl) hPM _))

end BPSW.ArcSmoothed

#check @BPSW.ArcSmoothed.energy
#check @BPSW.ArcSmoothed.bound
#print axioms BPSW.ArcSmoothed.energy
#print axioms BPSW.ArcSmoothed.bound
