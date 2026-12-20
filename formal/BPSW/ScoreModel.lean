import BPSW.ScoreAffine
import BPSW.ScoreSieve

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange BPSW.MasterCrt

namespace BPSW.ScoreModel

variable {S R : Finset ℕ} {M z r : ℕ} {a : Pack S M z} {e : ℝ}

noncomputable def scale (R : Finset ℕ) (q : ℕ) : ℝ :=
  (1 + if q ∈ R then 1/2 else 0) / q.totient

noncomputable def factor (u q : ℕ) : ℝ := if q ∣ u then 1 + 6/(q:ℝ) else 1
noncomputable def price (S : Finset ℕ) (u : ℕ) := ∏ q ∈ S, factor u q

noncomputable def mask (R : Finset ℕ) (u q : ℕ) : ℝ :=
  if q ∣ u then 0 else scale R q

theorem point (R : Finset ℕ) {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    0 ≤ scale R q ∧ scale R q ≤ 1/2 ∧ scale R q ≤ 3/q := by
  have hh : (5:ℝ) ≤ q := by exact_mod_cast hq
  have h : (0:ℝ) < q-1 := by linarith
  have hu : (0:ℝ) < q := by linarith
  rw [scale,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  split <;> refine ⟨by positivity,?_,?_⟩ <;> field_simp <;> linarith

theorem one (R : Finset ℕ) (u : ℕ) {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    1 - mask R u q ≤ (1-scale R q)*factor u q := by
  rw [mask,factor]
  split
  · have hh : (5:ℝ) ≤ q := by exact_mod_cast hq
    have hu : (0:ℝ) < q := by linarith
    have h : (0:ℝ) < q-1 := by linarith
    rw [scale,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
    split <;> field_simp <;> nlinarith
  exact le_of_eq (mul_one _).symm

theorem smaller {R' : Finset ℕ} (hr : R' ⊆ R) (u q : ℕ) :
    0 ≤ mask R' u q ∧ mask R' u q ≤ scale R q := by
  have hp (F) : 0 ≤ scale F q := by unfold scale; split <;> positivity
  unfold mask
  split
  · exact ⟨le_rfl,hp R⟩
  refine ⟨hp R',div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (Nat.cast_nonneg _)⟩
  split_ifs with h h' <;> norm_num
  exact (h' (hr h)).elim

theorem bound (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (R : Finset ℕ) (u : ℕ) :
    model S (mask R u) ≤ model S (scale R)*price S u := by
  rw [model,model,price,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun q hq => sub_nonneg.mpr ?_)
    (fun q hq => one R u (hp q hq) (hS q hq))
  exact (smaller (Finset.Subset.rfl (s := R)) u q).2.trans
    ((point R (hp q hq) (hS q hq)).2.1.trans (by norm_num))

end BPSW.ScoreModel

#check @BPSW.ScoreModel.point
#check @BPSW.ScoreModel.one
#check @BPSW.ScoreModel.smaller
#check @BPSW.ScoreModel.bound
#print axioms BPSW.ScoreModel.point
#print axioms BPSW.ScoreModel.one
#print axioms BPSW.ScoreModel.smaller
#print axioms BPSW.ScoreModel.bound
