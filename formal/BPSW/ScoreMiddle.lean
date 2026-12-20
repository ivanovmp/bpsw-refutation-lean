import BPSW.CleanSupply

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PrimeInput BPSW.MasterCrt

namespace BPSW.ScoreMiddle

variable {T Z B i r X K H : ℕ}

noncomputable def toll (T B r : ℕ) := (Real.log r - Real.log T) / Real.log B

noncomputable def total (T Z B i : ℕ) :=
  ∑ r ∈ medium T Z i, toll T B r

theorem mem (ht : 3 ≤ T) :
    r ∈ medium T Z i ↔ r.Prime ∧ T < r ∧ r ≤ Z ∧ r ∣ i+1 := by
  simp only [medium,mid,plus,Finset.mem_inter,Finset.mem_filter,mem_low,
    Nat.mem_primeFactors,Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro ⟨⟨⟨h,_,hz⟩,hl⟩,⟨_,hd⟩,_⟩
    exact ⟨h,hl,hz,hd⟩
  rintro ⟨h,hl,hz,hd⟩
  exact ⟨⟨⟨h,by omega,hz⟩,hl⟩,⟨h,hd⟩,h,by omega,hz⟩

theorem nonneg (ht : 3 ≤ T) (hb : 1 < B) (i Z : ℕ) : 0 ≤ total T Z B i := by
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hh : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hb.le)
  exact Finset.sum_nonneg fun r hr => div_nonneg
    (sub_nonneg.mpr (Real.log_le_log hp (Nat.cast_le.mpr ((mem ht).mp hr).2.1.le))) hh

theorem single (ht : 3 ≤ T) (hb : 1 < B) (h : total T Z B i ≤ 1) :
    modulus (medium T Z i) ≤ B*T^(medium T Z i).card := by
  have hp : 0 < T := by omega
  have hl := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < B)
  have hr (r) (h : r ∈ medium T Z i) : 0 < (r:ℝ) :=
    Nat.cast_pos.mpr ((mem ht).mp h).1.pos
  have he : 0 < ∏ r ∈ medium T Z i, (r:ℝ) := Finset.prod_pos hr
  rw [total] at h
  unfold toll at h
  rw [← Finset.sum_div,div_le_iff₀ hl,one_mul,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul] at h
  rw [modulus,← Nat.cast_le (α := ℝ),Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,
    ← Real.log_le_log_iff he (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_prod (fun r hr' => (hr r hr').ne')]
  linarith only [h]

theorem joint (ht : 3 ≤ T) (hi : i+1 ≤ X) (hx : X ≤ H*T^K)
    (hk : K ≤ (medium T Z i).card) :
    modulus (medium T Z i) * modulus (large Z X i) ≤ H*T^(medium T Z i).card :=
  (Nat.le_of_dvd (Nat.succ_pos i) (PrimeProduct.divides T Z X i)).trans
    (hi.trans (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))))

end BPSW.ScoreMiddle

#check @BPSW.ScoreMiddle.mem
#check @BPSW.ScoreMiddle.nonneg
#check @BPSW.ScoreMiddle.single
#check @BPSW.ScoreMiddle.joint
#print axioms BPSW.ScoreMiddle.mem
#print axioms BPSW.ScoreMiddle.nonneg
#print axioms BPSW.ScoreMiddle.single
#print axioms BPSW.ScoreMiddle.joint
