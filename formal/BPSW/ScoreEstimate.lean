import BPSW.ScoreMask
import BPSW.ScoreRaw

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange BPSW.MasterCrt BPSW.ScoreModel
open BPSW.ScoreMask BPSW.ScoreSieve BPSW.PrimeInput BPSW.ScoreMiddle

namespace BPSW.ScoreEstimate

variable {X T Z B H K : ℕ} {S R : Finset ℕ} {M z : ℕ} {a : Pack S M z} {e : ℝ}

noncomputable def predicted (T Z B K : ℕ) (R : Finset ℕ) (U : Family) (u : ℕ) :=
  (2:ℝ)^K * eval U (mask R u) +
    ∑ r ∈ mid T Z, toll T B r * (eval U (strike r u) / (r.totient:ℝ))

noncomputable def rate (T Z B K : ℕ) (S R : Finset ℕ) :=
  (2:ℝ)^K * model S (scale R) +
    model S (scale ∅) * ∑ r ∈ mid T Z, toll T B r / ((r:ℝ)-2)

theorem toll_pos (ht : 3 ≤ T) (hb : 1 < B) (r) (hr : r ∈ mid T Z) :
    0 ≤ toll T B r := by
  have hh : 0 < T := by omega
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Finset.mem_filter.mp hr).2.le)))
    (Real.log_nonneg (by exact_mod_cast hb.le))

theorem main (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1)
    (ht : 3 ≤ T) (hb : 1 < B) (hs : mid T Z ⊆ S) (K u : ℕ) :
    predicted T Z B K R a.U u ≤ price S u / (1-e) * rate T Z B K S R := by
  unfold predicted rate
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left (eff hp hS ha hu he u)
    (by positivity)).trans_eq (by ring)) ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  exact (mul_le_mul_of_nonneg_left (marked hp hS ha hu he (hs hr) u)
    (toll_pos ht hb r hr)).trans_eq (by ring)

variable (b : ScoreRaw.Source X T Z B H K S R)
noncomputable def bulk := ∑ u ∈ b.F, b.w u * price S u

noncomputable def residual (a : Pack S M z) :=
  ∑ u ∈ b.F, b.w u * (score T Z B K R a.U (u+1) - predicted T Z B K R a.U u)

theorem upper (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hs : mid T Z ⊆ S) :
    ScoreRaw.upper b a ≤ residual b a + bulk b / (1-e) * rate T Z B K S R := by
  rw [ScoreRaw.upper,residual,bulk,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu' => ?_
  have h := mul_le_mul_of_nonneg_left (main b.hp hS ha hu he b.ht b.hb hs K u)
    (b.pos u hu')
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem size (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hs : mid T Z ⊆ S)
    (hv : 0 < b.V) {N : ℝ} (h : residual b a + bulk b / (1-e) * rate T Z B K S R +
      N*b.V ≤ ScoreRaw.lower b) : N ≤ ((ScoreRaw.raw b ha).I.card:ℝ) :=
  ScoreRaw.size b ha hv ((add_le_add (upper b hS ha hu he hs) le_rfl).trans h)

end BPSW.ScoreEstimate

#check @BPSW.ScoreEstimate.toll_pos
#check @BPSW.ScoreEstimate.main
#check @BPSW.ScoreEstimate.upper
#check @BPSW.ScoreEstimate.size
#print axioms BPSW.ScoreEstimate.toll_pos
#print axioms BPSW.ScoreEstimate.main
#print axioms BPSW.ScoreEstimate.upper
#print axioms BPSW.ScoreEstimate.size
