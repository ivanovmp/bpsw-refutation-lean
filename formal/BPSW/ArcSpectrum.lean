import BPSW.ArcSmooth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcSpectrum


open BPSW.ArcGrid BPSW.ArcSmooth BPSW.ArcNode
variable {α : Type} {M m : ℕ} [NeZero M] {P : ℝ}

noncomputable def smooth (m : ℕ) (P : ℝ) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (j : ZMod M) := ∑ x ∈ E, f x * (L m P (z x) j : ℂ)

noncomputable def signal (P : ℝ) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (k : ℤ) := ∑ x ∈ E, f x * e (z x / P * k)

noncomputable def spectrum (m : ℕ) (P : ℝ) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (k : ℤ) := ((slope m k:ℂ) * e ((1/2:ℝ)*k)) * signal P E f z k

theorem synthesis (m : ℕ) (hP : 0 < P) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (j : ZMod M) : smooth m P E f z j = poly m (spectrum m P E f z) j := by
  simp only [smooth,expand m hP,poly,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [spectrum,signal,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [amp,add_mul,e_add]
  ring

theorem energy (h : 2*m < M) (hP : 0 < P) (E : Finset α) (f : α → ℂ) (z : α → ℝ) :
    (∑ j : ZMod M, ‖smooth m P E f z j‖^2) / (M:ℝ) =
      ∑ k ∈ freq m, slope m k ^ 2 * ‖signal P E f z k‖ ^ 2 := by
  simp only [synthesis m hP,parseval h,spectrum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_e,mul_one,mul_pow,sq_abs]

theorem bound (hm : 0 < m) (h : 2*m < M) (hP : 0 < P) (E : Finset α)
    (f : α → ℂ) (z : α → ℝ) :
    (∑ j : ZMod M, ‖smooth m P E f z j‖^2) / (M:ℝ) ≤
      ∑ k ∈ freq m, ‖signal P E f z k‖ ^ 2 := by
  rw [energy h hP]
  refine Finset.sum_le_sum fun k hk => mul_le_of_le_one_left (sq_nonneg _) ?_
  have h1 : |(k:ℝ)| ≤ m := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hk) : |k| ≤ (m:ℤ))
  have hs : 0 ≤ slope m k := div_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _)
  have he : slope m k ≤ 1 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by rw [one_mul]; exact sub_le_self _ (abs_nonneg _))
  exact pow_le_one₀ hs he

end BPSW.ArcSpectrum

#check @BPSW.ArcSpectrum.synthesis
#check @BPSW.ArcSpectrum.energy
#check @BPSW.ArcSpectrum.bound
#print axioms BPSW.ArcSpectrum.synthesis
#print axioms BPSW.ArcSpectrum.energy
#print axioms BPSW.ArcSpectrum.bound
