import BPSW.ArcCauchy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAction


open scoped ComplexConjugate
variable {α : Type}

noncomputable def form (E : Finset α) (w : ℝ) (f g : α → ℂ) : ℂ :=
  w * ∑ x ∈ E, conj (f x) * g x

noncomputable def energy (E : Finset α) (w : ℝ) (f : α → ℂ) : ℝ :=
  w * ∑ x ∈ E, ‖f x‖^2

noncomputable def act (E : Finset α) (K : α → α → ℂ) (f : α → ℂ) (x : α) : ℂ :=
  ∑ y ∈ E, K x y * f y

def Symm (E : Finset α) (K : α → α → ℂ) :=
  ∀ x ∈ E, ∀ y ∈ E, conj (K x y) = K y x

variable {E : Finset α} {K : α → α → ℂ} {w : ℝ}

theorem nonneg (hw : 0 ≤ w) (E : Finset α) (f : α → ℂ) : 0 ≤ energy E w f :=
  mul_nonneg hw (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem diagonal (E : Finset α) (w : ℝ) (f : α → ℂ) :
    form E w f f = (energy E w f : ℂ) := by
  simp only [form,energy,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.conj_mul']

theorem cs (hw : 0 ≤ w) (E : Finset α) (f g : α → ℂ) :
    ‖form E w f g‖^2 ≤ energy E w f * energy E w g := by
  rw [form,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw,mul_pow,energy,energy,
    mul_mul_mul_comm w _ w,← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq E (fun x => ‖f x‖) (fun x => ‖g x‖)

theorem move (h : Symm E K) (w : ℝ) (f g : α → ℂ) :
    form E w (act E K f) g = form E w f (act E K g) := by
  simp only [form,act,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [h _ hy _ hx]
  ring

theorem iterate_move (h : Symm E K) (w : ℝ) (f g : α → ℂ) (n : ℕ) :
    form E w ((act E K)^[n] f) g = form E w f ((act E K)^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',move h,ih,Function.iterate_succ_apply]

theorem double (h : Symm E K) (hw : 0 ≤ w) (f : α → ℂ) (n : ℕ) :
    energy E w ((act E K)^[n] f)^2 ≤ energy E w f * energy E w ((act E K)^[2*n] f) := by
  have he := iterate_move h w f ((act E K)^[n] f) n
  rw [diagonal,← Function.iterate_add_apply,← two_mul] at he
  have hc := cs hw E f ((act E K)^[2*n] f)
  rwa [← he,Complex.norm_real,Real.norm_of_nonneg (nonneg hw _ _)] at hc

end BPSW.MinorAction

#check @BPSW.MinorAction.nonneg
#check @BPSW.MinorAction.diagonal
#check @BPSW.MinorAction.cs
#check @BPSW.MinorAction.move
#check @BPSW.MinorAction.iterate_move
#check @BPSW.MinorAction.double
#print axioms BPSW.MinorAction.nonneg
#print axioms BPSW.MinorAction.diagonal
#print axioms BPSW.MinorAction.cs
#print axioms BPSW.MinorAction.move
#print axioms BPSW.MinorAction.iterate_move
#print axioms BPSW.MinorAction.double
