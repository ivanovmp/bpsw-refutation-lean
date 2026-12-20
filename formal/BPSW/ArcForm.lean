import BPSW.ArcTransport

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcForm


open BPSW.ArcTransport
open scoped ComplexConjugate
variable {ι α : Type}

noncomputable def quad (E : Finset α) (f : α → ℂ) (H : α → α → ℂ) :=
  ∑ x ∈ E, ∑ y ∈ E, f x * conj (f y) * H x y

noncomputable def spread (E : Finset α) (f : α → ℂ) (p : α → ι → ℝ) (i : ι) :=
  ∑ x ∈ E, f x * (p x i:ℂ)

theorem reindex (E : Finset α) (I : Finset ι) (f : α → ℂ)
    (p : α → ι → ℝ) (H : ι → ι → ℂ) :
    quad I (spread E f p) H = quad E f (fun x y => avg I (p x) (p y) H) := by
  let R (i j : ι) (x y : α) := f x * conj (f y) * ((↑(p x i * p y j):ℂ) * H i j)
  have he (i j : ι) : spread E f p i * conj (spread E f p j) * H i j =
      ∑ x ∈ E, ∑ y ∈ E, R i j x y := by
    rw [spread,spread,map_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [R,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp only [quad,he,avg,Finset.mul_sum]
  change (∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ E, ∑ y ∈ E, R i j x y) =
      ∑ x ∈ E, ∑ y ∈ E, ∑ i ∈ I, ∑ j ∈ I, R i j x y
  rw [← Finset.sum_product',Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_product I I (fun t => R t.1 t.2 x y)

theorem transfer (E : Finset α) (I : Finset ι) (f : α → ℂ)
    (p : α → ι → ℝ) (H : ι → ι → ℂ) (K : α → α → ℂ) (w : α → α → ℝ)
    (h : ∀ x ∈ E, ∀ y ∈ E, ‖K x y - avg I (p x) (p y) H‖ ≤ w x y) :
    ‖quad E f K - quad I (spread E f p) H‖ ≤
      ∑ x ∈ E, ∑ y ∈ E, w x y * (‖f x‖ * ‖f y‖) := by
  rw [reindex]
  simp only [quad,← Finset.sum_sub_distrib,← mul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_))
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_right (h x hx y hy) (by positivity)

end BPSW.ArcForm

#check @BPSW.ArcForm.reindex
#check @BPSW.ArcForm.transfer
#print axioms BPSW.ArcForm.reindex
#print axioms BPSW.ArcForm.transfer
