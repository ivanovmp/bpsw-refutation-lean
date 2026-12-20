import BPSW.ArcData

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcMajorError


open BPSW.ArcBox BPSW.ArcNode BPSW.ArcError BPSW.ArcData BPSW.ArcClip
open BPSW.ArcSmooth BPSW.ArcForm

variable {b X Y L' M m : ℕ} [NeZero M] {S T A : Finset ℕ} {D B : ℕ → ℝ} {P : ℝ}

noncomputable def smoothed (M m : ℕ) [NeZero M] (P : ℝ)
    (E : Finset Triple) (f : Triple → ℂ) (z : Triple → ℝ) (X lam : ℝ) :=
  quad (Finset.univ : Finset (ZMod M)) (spread E f (fun x => prob m P (z x)))
    (fun i j => clip X lam (pt P i) (pt P j))

noncomputable def error (b Y L : ℕ) (μ lam : ℝ) :=
  (2 + (L:ℝ)*Y*μ * (512*(1+Real.log (↑(16*Y*L:ℕ):ℝ)) + 3072*|lam|)) *
    (128*(L:ℝ)*Y*(b:ℝ)^12)

theorem bound {G q : ℕ} [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (d : Cell b X Y L' A S T D B) (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P)
    (lam : ℝ) :
    let E := box A S T
    let f := coeff G q c r D B
    let z := logPt Y L'
    ‖form E f z L' lam - smoothed M m P E f z L' lam‖ ≤ error b Y L' (mu P M) lam := by
  intro E f z
  have hp' : 0 < P := by linarith
  have hn : 0 ≤ mu P M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (NeZero.pos M))
    unfold mu
    positivity
  have hj : Y ≤ 16*Y*L' := by
    exact (show Y ≤ 16*Y by omega).trans (Nat.le_mul_of_pos_right _ d.hl)
  obtain ⟨R,hr,hs⟩ := d.short
  let w := ArcFee.fee Y L' (mu P M) lam
  have he := ArcWeight.bound (G := G) (q := q) c r d.hb d.hx d.hL d.hY d.ha d.hc
    d.hu hs d.hd hr w (ArcFee.nonneg Y (Nat.cast_nonneg _) hn lam)
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right
    (ArcFee.bound d.hY hj (Nat.cast_nonneg L') hn lam) (by positivity)))
  exact ArcForm.transfer E Finset.univ f (fun x => prob m P (z x))
    (fun i j => clip L' lam (pt P i) (pt P j))
    (fun x y => K lam (arg L' (z x) (z y))) (fun x y => w ((num x:ℤ)-num y))
    (fun x hx y hy => single d.hY d.hl hm hM hp x y
      (valid d x hx).1 (valid d y hy).1 (valid d x hx).2 (valid d y hy).2 lam)

end BPSW.ArcMajorError

#check @BPSW.ArcMajorError.bound
#print axioms BPSW.ArcMajorError.bound
