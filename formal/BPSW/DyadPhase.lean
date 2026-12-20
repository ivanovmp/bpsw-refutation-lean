import BPSW.DyadAverage
import BPSW.DyadTaylor
import BPSW.ArcLipschitz

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DyadPhase


open BPSW.TwistSeries BPSW.ArcNode BPSW.DyadAverage
variable {q k n j N U : ℕ} {t v : ℝ}

noncomputable def coeff (q : ℕ) (t : ℝ) (n i : ℕ) : ℝ :=
  (-1:ℝ)^i*t*(q:ℝ)^i / (2*Real.pi*(i:ℝ)*(n:ℝ)^i)

noncomputable def phase (k : ℕ) (c : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.Ioc 0 k, c i * (j:ℝ)^i

noncomputable def total (k U : ℕ) (c : ℕ → ℝ) := ∑ j ∈ Finset.Ioc 0 U, e (phase k c j)

private theorem eqn (q k j : ℕ) (t : ℝ) (hn : 0 < n) :
    2*Real.pi*phase k (coeff q t n) j =
      t * ∑ i ∈ Finset.Ioc 0 k, (-1:ℝ)^i * ((q:ℝ)*j/n)^i/i := by
  rw [phase,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_Ioc.mp hi).1
  rw [coeff,div_pow,mul_pow]
  field_simp

theorem point (q k j : ℕ) (t : ℝ) (hn : 0 < n) :
    ‖spin t (n+q*j) - spin t n * e (phase k (coeff q t n) j)‖ ≤
      |t| * ((q:ℝ)*j/n)^(k+1) := by
  let x := (q:ℝ)*j/n
  let a := phase k (coeff q t n) j
  let y := t*(-Real.log (1+x)) - 2*Real.pi*a
  have he : Real.log (↑(n+q*j:ℕ):ℝ) = Real.log n + Real.log (1+x) := by
    rw [← Real.log_mul (by positivity) (by unfold x; positivity : 1+x ≠ 0)]
    congr 1
    unfold x
    push_cast
    field_simp
  have hid : spin t (n+q*j) = spin t n * e a * Complex.exp (Complex.I * (y:ℂ)) := by
    unfold spin e
    rw [← Complex.exp_add,← Complex.exp_add,he]
    congr 1
    unfold y
    push_cast
    ring
  have hnorm : ‖e a‖ = 1 := by
    simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hi : ‖Complex.exp (Complex.I*(y:ℂ)) - 1‖ ≤ |y| := by
    rw [← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [hid,show spin t n * e a * Complex.exp (Complex.I * (y:ℂ)) - spin t n * e a =
    spin t n * e a * (Complex.exp (Complex.I * (y:ℂ)) - 1) by ring,norm_mul,norm_mul,
    norm_spin,hnorm,one_mul,one_mul]
  refine hi.trans ?_
  unfold y a
  rw [eqn q k j t hn,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (DyadTaylor.bound x (by unfold x; positivity) k) (abs_nonneg _)

theorem row_bound (hn : N < n) (hN : 0 < N)
    (he : |t| * ((q:ℝ)*U/N)^(k+1) ≤ v)
    (h : ‖total k U (coeff q t n)‖ ≤ U*v) :
    ‖row q U t n‖ ≤ 2*U*v := by
  have hn' := hN.trans hn
  have hp (j : ℕ) (hj : j ∈ Finset.Ioc 0 U) :
      ‖spin t (n+q*j) - spin t n * e (phase k (coeff q t n) j)‖ ≤ v := by
    refine (point q k j t hn').trans (le_trans ?_ he)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hj).2) (Nat.cast_nonneg q : (0:ℝ) ≤ q))
        (Nat.cast_nonneg n)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Nat.cast_le.mpr hn.le))) _) (abs_nonneg _)
  have he' := (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,
    Nat.sub_zero] at he'
  have hu := norm_add_le (row q U t n - spin t n * total k U (coeff q t n))
    (spin t n * total k U (coeff q t n))
  rw [sub_add_cancel,norm_mul,norm_spin,one_mul] at hu
  exact hu.trans ((add_le_add he' h).trans_eq (by ring))

end BPSW.DyadPhase

#check @BPSW.DyadPhase.point
#check @BPSW.DyadPhase.row_bound
#print axioms BPSW.DyadPhase.point
#print axioms BPSW.DyadPhase.row_bound
