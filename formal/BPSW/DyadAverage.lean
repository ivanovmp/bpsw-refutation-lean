import BPSW.DyadTranslate

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DyadAverage


open BPSW.WideBlocks BPSW.TwistSeries
variable {N U q : ℕ} {χ : DirichletCharacter ℂ q} {z : ℂ} {v : ℝ} {S : Finset ℕ}

noncomputable def row (q U : ℕ) (t : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.Ioc 0 U, spin t (n+q*j)

private theorem sums (hv : 0 ≤ v) (hs : 0 ≤ z.re)
    (hcard : (S.card:ℝ) ≤ N*v)
    (hrow : ∀ n ∈ Finset.Ioc N (2*N), n ∉ S → ‖row q U z.im n‖ ≤ 2*U*v) :
    ‖∑ n ∈ Finset.Ioc N (2*N), (weight z.re N n:ℂ) * χ n * row q U z.im n‖ ≤
      3*N*U*v := by
  let I := Finset.Ioc N (2*N)
  have hc : I.card = N := by unfold I; rw [Nat.card_Ioc]; omega
  have he (n : ℕ) (hn : n ∈ I) : ‖(weight z.re N n:ℂ) * χ n * row q U z.im n‖ ≤
      2*U*v + if n ∈ S then (U:ℝ) else 0 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    have hp : 0 < N := by omega
    have hw : ‖(weight z.re N n:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,weight,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs
        (sub_nonpos.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl.le))))
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hw (norm_nonneg _)
      (χ.norm_le_one _))).trans ?_
    split
    · refine le_add_of_nonneg_of_le (by positivity) ((norm_sum_le _ _).trans ?_)
      simp [norm_spin]
    · next h => simpa only [add_zero] using hrow n hn h
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hc,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  have hsub : (↑(I.filter fun n => n ∈ S).card:ℝ) ≤ N*v :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2)) hcard
  linarith only [mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg U)]

theorem bound (χ : DirichletCharacter ℂ q) (hs : 0 ≤ z.re)
    (hu : 0 < U) (hv : 0 ≤ v) (hn : q*U ≤ N) (hq : (↑(q*U:ℕ):ℝ) ≤ N*v)
    (hcard : (S.card:ℝ) ≤ N*v)
    (hrow : ∀ n ∈ Finset.Ioc N (2*N), n ∉ S → ‖row q U z.im n‖ ≤ 2*U*v) :
    ‖total χ z N‖ ≤ 5*N*v := by
  let G (j n : ℕ) := (weight z.re N n:ℂ)*χ n*spin z.im (n+q*j)
  let F (j : ℕ) := ∑ n ∈ Finset.Ioc N (2*N), G j n
  let J := Finset.Ioc 0 U
  have hc : J.card = U := by simp [J]
  have ht (j : ℕ) (hj : j ∈ J) : ‖total χ z N - F j‖ ≤ 2*(N*v) := by
    have hh := Nat.mul_le_mul_left q (Finset.mem_Ioc.mp hj).2
    exact (DyadTranslate.shift χ hs (hh.trans hn) (dvd_mul_right q j)).trans
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hh).trans hq) (by norm_num))
  have he : ‖(U:ℂ)*total χ z N - ∑ j ∈ J, F j‖ ≤ U*(2*(N*v)) := by
    have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum ht)
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc,Finset.sum_const,nsmul_eq_mul,hc] at hh
    exact hh
  have hf : ‖∑ j ∈ J, F j‖ ≤ 3*N*U*v := by
    unfold F G
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact sums hv hs hcard hrow
  have hm := norm_add_le ((U:ℂ)*total χ z N - ∑ j ∈ J, F j) (∑ j ∈ J, F j)
  rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at hm
  refine le_of_mul_le_mul_left (hm.trans ((add_le_add he hf).trans_eq ?_)) (by positivity)
  ring

end BPSW.DyadAverage

#check @BPSW.DyadAverage.bound
#print axioms BPSW.DyadAverage.bound
