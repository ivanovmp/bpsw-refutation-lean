import BPSW.DyadPhase

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.FibreSpace


open BPSW.DyadPhase
variable {N q d m n : ℕ} {t : ℝ}

private theorem mag (q d n : ℕ) (t : ℝ) :
    |coeff q t n d| = |t| * (q:ℝ)^d / (2*Real.pi*(d:ℝ)*(n:ℝ)^d) := by
  rw [coeff,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)^d),abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(d:ℝ)*(n:ℝ)^d)]

theorem small (hd : 1 ≤ d) (hn : N < n) (ht : |t| * (q:ℝ)^d < (N:ℝ)^d) :
    |coeff q t n d| < 1/4 := by
  have hn' : 0 < n := by omega
  have h₁ : (4:ℝ) ≤ 2*Real.pi*(d:ℝ) := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact (by linarith [Real.two_le_pi] : (4:ℝ) ≤ 2*Real.pi).trans
      (le_mul_of_one_le_right (by positivity) hh)
  rw [mag,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ (4:ℝ)]
  exact (mul_lt_mul_of_pos_left ht (by norm_num : (0:ℝ) < 4)).trans_le
    (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn.le) d)
      (by positivity) (by positivity))

theorem spacing (hd : 1 ≤ d) (hn : 0 < n) (hm : n ≤ m) (q : ℕ) (t : ℝ) :
    ((m:ℝ)-n) * (|t| * (q:ℝ)^d) ≤
      2*Real.pi*n*(m:ℝ)^d * |coeff q t n d - coeff q t m d| := by
  have hm' := hn.trans_le hm
  let x := ((m:ℝ)-n)/n
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm)) (by positivity)
  have he : 1+x = (m:ℝ)/n := by unfold x; field_simp; ring
  have hb : (d:ℝ)*x ≤ ((m:ℝ)/n)^d-1 := by
    have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ x) d
    rw [he] at h
    linarith
  have hdiff : coeff q t n d - coeff q t m d = coeff q t m d * (((m:ℝ)/n)^d-1) := by
    unfold coeff
    rw [div_pow]
    field_simp
  rw [hdiff,abs_mul,mag,abs_of_nonneg ((by positivity : 0 ≤ (d:ℝ)*x).trans hb)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ |t| * (q:ℝ)^d / (2*Real.pi*(d:ℝ)*(m:ℝ)^d))) (by positivity))
  apply le_of_eq
  unfold x
  field_simp

theorem close {x y : ℝ} {M : ℕ} (hm : 4 ≤ M) (hx : |x| < 1/4) (hy : |y| < 1/4)
    (he : ⌊(M:ℝ)*x⌋ ≡ ⌊(M:ℝ)*y⌋ [ZMOD (M:ℤ)]) :
    (M:ℝ)*|x-y| ≤ 1 := by
  have hp : (4:ℝ) ≤ M := by exact_mod_cast hm
  have hl := (abs_lt.mp hx).1
  have hu := (abs_lt.mp hx).2
  have hl' := (abs_lt.mp hy).1
  have hu' := (abs_lt.mp hy).2
  have hi : |⌊(M:ℝ)*y⌋ - ⌊(M:ℝ)*x⌋| < (M:ℤ) := by
    have hh : |(⌊(M:ℝ)*y⌋:ℝ) - (⌊(M:ℝ)*x⌋:ℝ)| < M := by
      apply abs_lt.mpr
      constructor <;> nlinarith [Int.floor_le ((M:ℝ)*x),Int.floor_le ((M:ℝ)*y),
        Int.lt_floor_add_one ((M:ℝ)*x),Int.lt_floor_add_one ((M:ℝ)*y)]
    exact_mod_cast hh
  have hid : ⌊(M:ℝ)*y⌋ = ⌊(M:ℝ)*x⌋ := by
    by_contra h
    exact hi.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h))
      (by rcases le_total 0 (⌊(M:ℝ)*y⌋ - ⌊(M:ℝ)*x⌋) with hz|hz
          · rw [abs_of_nonneg hz]; exact he.dvd
          · rw [abs_of_nonpos hz]; exact dvd_neg.mpr he.dvd))
  have hl₁ := Int.floor_le ((M:ℝ)*y)
  have hl₂ := Int.lt_floor_add_one ((M:ℝ)*y)
  rw [hid] at hl₁ hl₂
  rw [← abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),← abs_mul,mul_sub]
  exact abs_le.mpr ⟨by linarith [Int.floor_le ((M:ℝ)*x)],
    by linarith [Int.lt_floor_add_one ((M:ℝ)*x)]⟩

end BPSW.FibreSpace

#check @BPSW.FibreSpace.small
#check @BPSW.FibreSpace.spacing
#check @BPSW.FibreSpace.close
#print axioms BPSW.FibreSpace.small
#print axioms BPSW.FibreSpace.spacing
#print axioms BPSW.FibreSpace.close
