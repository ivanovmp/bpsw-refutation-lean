import BPSW.ArcSmoothed

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcTotal


variable {α β : Type} {I : Finset α} {J : Finset β} {G b W Y P : ℝ}

theorem budget (F : α → β → ℂ) (S : α → β → ℝ)
    (hG : 0 < G) (hb : 0 < b) (hW : 0 < W) (hY : 0 < Y) (hp : 0 < P)
    (hcard : ((I.card:ℝ)*J.card)/G ≤ 5*b^192/Y)
    (h : ∀ i ∈ I, ∀ j ∈ J,
      ‖F i j‖ ≤ W*Y^2 / (80*b^202) + 7/(P*W) * S i j)
    (hs : (∑ i ∈ I, ∑ j ∈ J, S i j) ≤ G*P*W^2*Y/(112*b^10)) :
    ‖(∑ i ∈ I, ∑ j ∈ J, F i j) / (G:ℂ)‖ ≤ W*Y/b^10 / 8 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hG]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (h i hi)))) hG.le).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ W*Y^2/(80*b^202))
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 7/(P*W)/G)
  refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans_eq ?_)
  · ring
  · field_simp
    ring

open BPSW.ArcNodes

theorem card {b G Y : ℕ} (hG : 0 < G) (hb : 1 ≤ b) (hYG : Y ≤ G)
    (hfac : (b^64).factorial ∣ G) (hcut : 4*(b^64)^2*b^64 < Y) :
    (((centers (b^64)).card:ℝ)*(offsets (width G (b^64) Y)).card)/G ≤
      5*(b:ℝ)^192/Y := by
  have he : (major (b^64) (b^64) Y G).card =
      (centers (b^64)).card * (offsets (width G (b^64) Y)).card := by
    exact (Finset.card_image_of_injOn (ArcLift.injOn hG hfac hcut)).trans (Finset.card_product _ _)
  have hp := Nat.one_le_pow 64 b hb
  have hh := ArcNodes.bound (show 0 < Y by omega) hp hp hYG
  rw [he,Nat.cast_mul] at hh
  refine hh.trans_eq ?_
  push_cast
  ring

end BPSW.ArcTotal

#check @BPSW.ArcTotal.budget
#check @BPSW.ArcTotal.card
#print axioms BPSW.ArcTotal.budget
#print axioms BPSW.ArcTotal.card
