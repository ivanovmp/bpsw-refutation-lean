import BPSW.ScoreError

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask
open BPSW.ScoreClass BPSW.ShortJoin BPSW.ShortPair BPSW.PrimeInput BPSW.ScoreMiddle
open BPSW.ScoreError BPSW.ScoreEstimate

namespace BPSW.ScoreResidual

variable {F V R S : Finset ℕ} {w : ℕ → ℝ} {M z r Q T Z B X K H : ℕ} {E : ℕ → ℝ}

theorem charge (hp : Primes V) (hv : modulus V ≤ Q) (ht : 3 ≤ T) (hb : 1 < B) (Z : ℕ) :
    (∑ r ∈ mid T Z with r ∈ V, toll T B r) ≤ Real.log Q / Real.log B := by
  have hh (r) (hr : r ∈ V) : 0 < (r:ℝ) := Nat.cast_pos.mpr (hp r hr).pos
  have hm : 0 < (modulus V:ℝ) := by
    rw [modulus,Nat.cast_prod]; exact Finset.prod_pos hh
  have hs : Real.log (modulus V) ≤ Real.log Q :=
    Real.log_le_log hm (Nat.cast_le.mpr hv)
  rw [modulus,Nat.cast_prod,Real.log_prod (fun r hr => (hh r hr).ne')] at hs
  unfold toll
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hs)
    (Real.log_nonneg (by exact_mod_cast hb.le))
  refine le_trans (Finset.sum_le_sum (g := fun r : ℕ => Real.log (r:ℝ)) fun _ _ =>
    sub_le_self _ (Real.log_nonneg (x := (T:ℝ)) (by exact_mod_cast (show 1 ≤ T by omega)))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hr => (Finset.mem_filter.mp hr).2)
    (fun r hr _ => Real.log_nonneg (by exact_mod_cast (hp r hr).pos))

theorem combined (h : Control F w S Q E) (hq : 1 ≤ Q) (ht : 3 ≤ T) (hb : 1 < B) (Z : ℕ) :
    (∑ r ∈ mid T Z, toll T B r * due S Q E r) ≤ Real.log Q / Real.log B * budget S Q E := by
  simp only [due,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm,budget,Finset.mul_sum]
  refine Finset.sum_le_sum fun V hv => ?_
  have hi := mem_box.mp hv
  have hp : Primes V := fun q hq => h.hp q (hi.1 hq)
  have hc := mul_le_mul_of_nonneg_right (charge hp hi.2 ht hb Z) (h.pos _ hv)
  refine le_trans (le_trans (le_of_eq ?_) hc) (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (h.pos _ hv) (one_le_pow₀ (by norm_num)))
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hq))
      (Real.log_nonneg (by exact_mod_cast hb.le))))
  rw [Finset.sum_mul,Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by split <;> simp

variable (b : ScoreRaw.Source X T Z B H K S R) (a : Pack S M z)

theorem identity :
    residual b a = 2^K * err b.F b.w R a.U +
      ∑ r ∈ mid T Z, toll T B r * mark b.F b.w r a.U := by
  simp only [mark,err,Finset.mul_sum]
  rw [Finset.sum_comm (s := mid T Z),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hi : medium T Z (u+1) = (mid T Z).filter fun r => r ∣ u+2 := by
    ext r
    rw [ScoreMiddle.mem b.ht,mid,Finset.mem_filter,Finset.mem_filter,mem_low]
    exact ⟨fun ⟨p,t,z,d⟩ => ⟨⟨⟨p,b.ht.trans t.le,z⟩,t⟩,d⟩,
      fun ⟨⟨⟨p,_,z⟩,t⟩,d⟩ => ⟨p,t,z,d⟩⟩
  rw [score,predicted,ScoreMiddle.total,hi,Finset.sum_filter,Finset.mul_sum]
  rw [show ∀ x y v s t : ℝ, x * (y+v-(s+t)) = x*y-x*s + x*(v-t) by intros; ring,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun r _ => by split <;> ring

theorem upper (h : Control b.F b.w S Q E) (hq : 1 ≤ Q) (hl : Z*M ≤ Q)
    (hs : mid T Z ⊆ S) :
    residual b a ≤ (2^K + Real.log Q / Real.log B) * budget S Q E := by
  rw [identity,add_mul]
  have hm : M ≤ Q := (Nat.le_mul_of_pos_left M (by have := b.ht; have := b.hz; omega :
    0 < Z)).trans hl
  refine add_le_add (mul_le_mul_of_nonneg_left (plain h a hm R) (by positivity))
    (le_trans ?_ (combined h hq b.ht b.hb Z))
  refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (toll_pos b.ht b.hb r hr)
  obtain ⟨hlow,ht⟩ := Finset.mem_filter.mp hr
  have hp := mem_low.mp hlow
  refine marked_sum h a (hs hr) ((Nat.mul_le_mul_right M hp.2.2).trans hl) ?_
  intro u hu hn
  exact (hp.1.coprime_iff_not_dvd.mpr fun hd =>
    ht.not_ge (b.smooth u hu (lt_of_le_of_ne (b.pos _ hu) (Ne.symm hn)) r hp.1 hd)).symm

end BPSW.ScoreResidual

#check @BPSW.ScoreResidual.charge
#check @BPSW.ScoreResidual.combined
#check @BPSW.ScoreResidual.identity
#check @BPSW.ScoreResidual.upper
#print axioms BPSW.ScoreResidual.charge
#print axioms BPSW.ScoreResidual.combined
#print axioms BPSW.ScoreResidual.identity
#print axioms BPSW.ScoreResidual.upper
