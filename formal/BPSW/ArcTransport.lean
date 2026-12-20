import BPSW.ArcSpectrum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcTransport


open scoped ComplexConjugate
variable {ι : Type} {I : Finset ι} {p q d e : ι → ℝ} {μ B C : ℝ}

theorem cost (hp : ∑ i ∈ I, p i = 1) (hq : ∑ i ∈ I, q i = 1)
    (hd : ∑ i ∈ I, d i * p i ≤ μ) (he : ∑ i ∈ I, e i * q i ≤ μ)
    (hc : 0 ≤ C) (B : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, p i * q j * (B + C * (d i + e j))) ≤ B + 2*μ*C := by
  have hh (i : ι) :
      ∑ j ∈ I, p i * q j * (B + C * (d i + e j)) =
        p i * B + d i * p i * C + p i * ((∑ j ∈ I, e j * q j)*C) := by
    calc
      _ = ∑ j ∈ I, ((p i * B + d i * p i * C) * q j + p i * (e j * q j * C)) := by
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hq,mul_one,← Finset.mul_sum,← Finset.sum_mul]
  simp only [hh,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hd hc,mul_le_mul_of_nonneg_right he hc]

noncomputable def avg (I : Finset ι) (p q : ι → ℝ) (H : ι → ι → ℂ) :=
  ∑ i ∈ I, ∑ j ∈ I, (↑(p i * q j):ℂ) * H i j

theorem pair (hp0 : ∀ i ∈ I, 0 ≤ p i) (hq0 : ∀ i ∈ I, 0 ≤ q i)
    (hp : ∑ i ∈ I, p i = 1) (hq : ∑ i ∈ I, q i = 1)
    (hd : ∑ i ∈ I, d i * p i ≤ μ) (he : ∑ i ∈ I, e i * q i ≤ μ)
    (hc : 0 ≤ C) (u : ℂ) (H : ι → ι → ℂ)
    (hu : ∀ i ∈ I, ∀ j ∈ I, ‖u - H i j‖ ≤ B + C * (d i + e j)) :
    ‖u - avg I p q H‖ ≤ B + 2*μ*C := by
  have hu' : u = ∑ i ∈ I, ∑ j ∈ I, (↑(p i * q j):ℂ) * u := by
    simp only [← Finset.sum_mul,← Complex.ofReal_sum,← Finset.mul_sum,hq,mul_one,hp,
      Complex.ofReal_one,one_mul]
  have hdiff : u - avg I p q H =
      ∑ i ∈ I, ∑ j ∈ I, (↑(p i * q j):ℂ) * (u - H i j) := by
    simp only [mul_sub,Finset.sum_sub_distrib,avg,← hu']
  rw [hdiff]
  refine le_trans ?_ (cost hp hq hd he hc B)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have h := mul_nonneg (hp0 i hi) (hq0 j hj)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hu i hi j hj) h

end BPSW.ArcTransport

#check @BPSW.ArcTransport.cost
#check @BPSW.ArcTransport.pair
#print axioms BPSW.ArcTransport.cost
#print axioms BPSW.ArcTransport.pair
