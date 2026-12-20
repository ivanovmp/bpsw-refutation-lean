import BPSW.MinorOrbit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDecay


open BPSW.MinorOrbit
variable {α β Ω : Type} [Fintype Ω] (A : Network α β Ω)
variable {b q : ℕ}

theorem nonneg (f : α → Ω → ℂ) : 0 ≤ size A f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def Split (b : ℕ) (f g : α → Ω → ℂ) := ∃ u v : ℂ,
    bilinear A f g = u+v ∧
    ‖u‖^2*(b:ℝ)^56 ≤ size A f * size A g ∧
    ‖v‖^2*(b:ℝ)^56 ≤ size A f * size A g

theorem combine {f g : α → Ω → ℂ} (hb : 2 ≤ b) (h : Split A b f g) :
    ‖bilinear A f g‖^2*(b:ℝ)^52 ≤ size A f * size A g := by
  obtain ⟨u,v,e,hu,hv⟩ := h
  have hs : ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
    nlinarith only [sq_nonneg (‖u‖-‖v‖)]
  have hh : 4*(b:ℝ)^52 ≤ (b:ℝ)^56 := by
    rw [show 56 = 4+52 by decide,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (le_trans (by decide : 4 ≤ 2^4) (Nat.pow_le_pow_left hb _))
  rw [e]
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖u+v‖)
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ (b:ℝ)^56 by positivity)
  linarith only [he,ht,hu,hv]

theorem one (hb : 2 ≤ b) {j : ℕ} (h : Split A b (vec A (j+1)) (vec A j)) :
    size A (vec A (j+1)) * (b:ℝ)^52 ≤ size A (vec A j) := by
  have he := combine A hb h
  rw [identity,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg A _),sq,mul_assoc] at he
  rcases (nonneg A (vec A (j+1))).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact nonneg A _
  exact le_of_mul_le_mul_left he hz

theorem iterate (hb : 2 ≤ b)
    (h : ∀ j < q, Split A b (vec A (j+1)) (vec A j)) :
    size A (vec A q) * (b:ℝ)^(52*q) ≤ size A (vec A 0) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,pow_add,mul_comm ((b:ℝ)^(52*q)),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (one A hb (h q (by omega))) (by positivity)).trans
      (ih fun j hj => h j (by omega))

end BPSW.MinorDecay

#check @BPSW.MinorDecay.nonneg
#check @BPSW.MinorDecay.combine
#check @BPSW.MinorDecay.one
#check @BPSW.MinorDecay.iterate
#print axioms BPSW.MinorDecay.nonneg
#print axioms BPSW.MinorDecay.combine
#print axioms BPSW.MinorDecay.one
#print axioms BPSW.MinorDecay.iterate
