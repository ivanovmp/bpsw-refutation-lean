import BPSW.TerminalLimit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalTheta


noncomputable def θ (i : ℕ) : Func := fun m l => Real.log (entry i l)/Real.log m
noncomputable def event (δ : ℝ) (i : ℕ) : Func := fun m l => if δ ≤ θ i m l then 1 else 0

variable {m n i N : ℕ} {l : List ℕ} {δ : ℝ}

theorem range (hm : 1 < m) (hl : l ∈ rows m n) (hi : i < n) :
    0 ≤ θ i m l ∧ θ i m l ≤ 1 := by
  have hp := SlotDivisors.member (show 0 < m by omega) hl hi
  have hh := Nat.pos_of_mem_divisors hp
  have hu := Nat.le_of_dvd (show 0 < m by omega) (Nat.mem_divisors.mp hp).1
  have he := Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ entry i l from hh))) he.le,
    (div_le_one he).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu))⟩

theorem total (hm : 1 < m) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, θ i m l = 1 := by
  unfold θ
  rw [← Finset.sum_div,SlotAxis.log_sum (by omega : 0 < m) hl,
    div_self (Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))).ne']

theorem major (hn : 2 ≤ N) (hu : δ < 1) (j : ℕ) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ 2*N ∧ Real.log y ≤ (1-δ)*Real.log (↑(2*N:ℕ):ℝ) ∧
      ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m (j+1), event δ 0 m l ≤ test y m l := by
  let A := (1-δ)*Real.log (↑(2*N:ℕ):ℝ)
  let S := (Finset.Icc 1 (2*N)).filter fun (a : ℕ) => Real.log a ≤ A
  have he : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,?_⟩
    rw [Nat.cast_one,Real.log_one]
    exact mul_nonneg (sub_nonneg.mpr hu.le)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))
  let y := S.max' ⟨1,he⟩
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp (show y ∈ S from S.max'_mem _)
  refine ⟨y,(Finset.mem_Icc.mp hy).1,(Finset.mem_Icc.mp hy).2,ha,?_⟩
  intro m hm l hl
  obtain ⟨h0,h1⟩ := Finset.mem_Ioc.mp hm
  have hh : 1 < m := by omega
  by_cases h : δ ≤ θ 0 m l
  · have hb : l.tail.prod ∈ S := by
      obtain ⟨h3,h4⟩ := (mem (by omega : 0 < m)).mp hl
      cases l with
      | nil => simp at h3
      | cons q l =>
        rw [List.prod_cons] at h4
        have hmul : 0 < q*l.prod := by omega
        have hq := Nat.pos_of_mul_pos_right hmul
        have ht := Nat.pos_of_mul_pos_left hmul
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht,
          (Nat.le_mul_of_pos_left _ hq).trans (h4.le.trans h1)⟩,?_⟩
        have hm' := Real.log_pos (by exact_mod_cast hh : 1 < (m:ℝ))
        change δ ≤ Real.log q/Real.log m at h
        have hdiv := (le_div_iff₀ hm').mp h
        have hlog : Real.log m = Real.log q + Real.log l.prod := by
          rw [← h4,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
        exact le_trans (show Real.log l.prod ≤ (1-δ)*Real.log m by linarith only [hdiv,hlog])
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (Nat.cast_le.mpr h1)) (sub_nonneg.mpr hu.le))
    rw [event,if_pos h,test,if_pos (Finset.le_max' _ _ hb)]
  · rw [event,if_neg h,test]; split <;> norm_num

end BPSW.TerminalTheta

#check @BPSW.TerminalTheta.range
#check @BPSW.TerminalTheta.total
#check @BPSW.TerminalTheta.major
#print axioms BPSW.TerminalTheta.range
#print axioms BPSW.TerminalTheta.total
#print axioms BPSW.TerminalTheta.major
