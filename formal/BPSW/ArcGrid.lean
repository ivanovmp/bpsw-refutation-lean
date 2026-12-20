import BPSW.ArcNode

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcGrid


open scoped ComplexConjugate
variable {M m : ℕ} [NeZero M]

noncomputable def freq (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)
noncomputable def wave (k : ℤ) (j : ZMod M) :=
  ZMod.stdAddChar (j * (-(k:ZMod M)))
noncomputable def poly (m : ℕ) (a : ℤ → ℂ) (j : ZMod M) :=
  ∑ k ∈ freq m, a k * wave k j

private theorem mean {k : ℤ} (h : |k| < (M:ℤ)) :
    (∑ j : ZMod M, wave k j) / (M:ℂ) = if k = 0 then 1 else 0 := by
  have he : -(k:ZMod M) = 0 ↔ k = 0 := by
    rw [neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hd
      by_contra hn
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
      have hh' : (M:ℤ) ≤ |k| := by simpa using Int.ofNat_le.mpr hh
      omega
    · rintro rfl
      exact dvd_zero _
  change ArcOrtho.kernel Finset.univ (-(k:ZMod M)) = _
  rw [ArcOrtho.full]
  simp only [he]

theorem average (h : 2*m < M) (a : ℤ → ℂ) :
    (∑ j : ZMod M, poly m a j) / (M:ℂ) = a 0 := by
  unfold poly
  rw [Finset.sum_comm,Finset.sum_div]
  have h0 : (0:ℤ) ∈ freq m := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have he (k : ℤ) (hk : k ∈ freq m) : |k| < (M:ℤ) := by
    have := Finset.mem_Icc.mp hk
    rw [abs_lt]
    omega
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · rw [← Finset.mul_sum,mul_div_assoc,mean (he _ h0),if_pos rfl,mul_one]
  intro k hk hn
  rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hk),if_neg hn,mul_zero]

theorem inner (h : 2*m < M) (a : ℤ → ℂ) {l : ℤ} (hl : l ∈ freq m) :
    (∑ j : ZMod M, poly m a j * conj (wave l j)) / (M:ℂ) = a l := by
  have he (k : ℤ) (hk : k ∈ freq m) : |k-l| < (M:ℤ) := by
    have := Finset.mem_Icc.mp hk
    have := Finset.mem_Icc.mp hl
    rw [abs_lt]
    omega
  have hu (j : ZMod M) (k : ℤ) : a k * wave k j * conj (wave l j) = a k * wave (k-l) j := by
    rw [mul_assoc]
    unfold wave
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,
      Int.cast_sub]
    congr 2
    ring
  simp only [poly,Finset.sum_mul,hu]
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_eq_single_of_mem l hl]
  · rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hl),if_pos (sub_self l),mul_one]
  intro k hk hn
  rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hk),if_neg (sub_ne_zero.mpr hn),mul_zero]

theorem parseval (h : 2*m < M) (a : ℤ → ℂ) :
    (∑ j : ZMod M, ‖poly m a j‖ ^ 2) / (M:ℝ) = ∑ k ∈ freq m, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    ← Complex.mul_conj']
  have he (j : ZMod M) : poly m a j * conj (poly m a j) =
      ∑ k ∈ freq m, (poly m a j * conj (wave k j)) * conj (a k) := by
    conv_lhs => rhs; rw [poly]
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  simp only [he]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul,← div_mul_eq_mul_div,inner h a hk]

end BPSW.ArcGrid

#check @BPSW.ArcGrid.average
#check @BPSW.ArcGrid.inner
#check @BPSW.ArcGrid.parseval
#print axioms BPSW.ArcGrid.average
#print axioms BPSW.ArcGrid.inner
#print axioms BPSW.ArcGrid.parseval
