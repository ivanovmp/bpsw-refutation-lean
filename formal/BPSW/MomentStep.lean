import BPSW.MomentFibre
import BPSW.MomentClass

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentStep


open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentSquare BPSW.MomentFibre
variable {k r s P Z W t h : ℕ}

theorem kept (hd : 2^h ∣ Z) (hb : 2*k^2*2^(t*k) ≤ 2^h) (a l : ℤ)
    (x : Grid k r) (hh : (Z:ℝ)/2^t ≤ ‖F Z a l x‖) :
    ‖F Z a l x‖^k ≤ 2 * ‖block (T k Z h) a l x‖ := by
  let D := Finset.univ.filter fun u : Rows k Z => ¬ MarkRepeat.Good (2^h) u
  have he : F Z a l x ^ k = block (T k Z h) a l x + block D a l x := by
    rw [expansion]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hc : 2 * D.card * 2^(t*k) ≤ Z^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^h by positivity)
    calc
      _ = 2 * (2^h * D.card) * 2^(t*k) := by ring
      _ ≤ 2 * (k^2 * Z^k) * 2^(t*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (MarkRepeat.bound (by positivity) hd))
      _ = 2 * k^2 * 2^(t*k) * Z^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  have hd' : 2 * ‖block D a l x‖ ≤ ‖F Z a l x‖^k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh k)
    rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
    have hu : ‖block D a l x‖ ≤ (D.card:ℝ) := by
      unfold block
      refine (norm_sum_le _ _).trans ?_
      simp [MomentGrid.norm_char]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      (by positivity)).trans (by exact_mod_cast hc)
  have ht := norm_add_le (block (T k Z h) a l x) (block D a l x)
  rw [← he,norm_pow] at ht
  linarith

theorem step (hp : 0 < P) (hz : Z = P*W) (hs : 1 ≤ s)
    (hd : 2^h ∣ Z) (hb : 2*k^2*2^(t*k) ≤ 2^h) (a l : ℤ)
    {w : Grid k r → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (P:ℝ) * H w (k+s) Z a l t ≤ 2^(2+2*s) * (P:ℝ)^(2*s) *
      ∑ c : Fin P, H (MomentSquare.next w (T k Z h) a l) s W (a+l*c.val) (l*P) (t+1) := by
  unfold H
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin P)),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hwx := hw x
  simp only [MomentSquare.next,← Finset.mul_sum]
  split_ifs with hh
  · have h1 := pow_le_pow_left₀ (by positivity) (kept hd hb a l x hh) 2
    have h2 := MomentClass.transfer hp hz hs a l x hh
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (by positivity)) hwx
    rw [show 2*(k+s) = k*2+2*s by ring,pow_add,pow_mul,pow_add 2 2]
    convert h3 using 1 <;> ring
  · simp only [mul_zero]
    have hn : ∀ c : Fin P, 0 ≤ (if (W:ℝ)/2^(t+1) ≤ ‖F W (a+l*c.val) (l*P) x‖ then
        ‖F W (a+l*c.val) (l*P) x‖^(2*s) else 0) := by
      intro c
      split <;> positivity
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ => hn c))

end BPSW.MomentStep

#check @BPSW.MomentStep.kept
#check @BPSW.MomentStep.step
#print axioms BPSW.MomentStep.kept
#print axioms BPSW.MomentStep.step
