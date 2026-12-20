import BPSW.ScoreModel

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange BPSW.MasterCrt BPSW.ScoreModel

namespace BPSW.ScoreMask

variable {S R : Finset ℕ} {M z r : ℕ} {a : Pack S M z} {e : ℝ}

noncomputable def strike (r u q : ℕ) :=
  if q = r then (0:ℝ) else mask ∅ u q

theorem uniform (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hz : 1 ≤ z)
    (hs : ∀ i ∈ S, i ≤ z) (n : ℕ) (hn : Even n) (R : Finset ℕ) :
    ∃ a : Pack S (z^(2*n+4)) z, Valid a ∧ Error a (scale R) (ShortTail.fee n) :=
  ShortSieve.uniform z hz S hp hs n hn (scale R) (fun q h => point R (hp q h) (hS q h))

theorem eff (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (u : ℕ) :
    eval a.U (mask R u) ≤ model S (scale R)*price S u / (1-e) := by
  refine (ScoreAffine.control ha hu he ?_ (fun q _ => smaller Finset.Subset.rfl u q)).trans
    (div_le_div_of_nonneg_right (bound hp hS R u) (sub_nonneg.mpr he.le))
  intro q hq
  have hh := point R (hp q hq) (hS q hq)
  exact ⟨hh.1,hh.2.1.trans_lt (by norm_num)⟩

theorem strike_model (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hr : r ∈ S) (u : ℕ) :
    model S (strike r u) / (r.totient:ℝ) ≤
      model S (scale ∅)*price S u / ((r:ℝ)-2) := by
  have hp' := hp r hr
  have h5 : (5:ℝ) ≤ r := by exact_mod_cast hS _ hr
  have ht := Nat.totient_pos.mpr hp'.pos
  have h2 : (0:ℝ) < r-2 := by linarith
  have hs : (0:ℝ) < r-1 := by linarith
  have hf : 1 ≤ factor u r := by unfold factor; split <;> simp; positivity
  have hn : 0 ≤ model (S.erase r) (mask ∅ u) := by
    refine Finset.prod_nonneg fun q hq => sub_nonneg.mpr ?_
    have h := (Finset.mem_erase.mp hq).2
    exact (smaller (Finset.Subset.rfl (s := ∅)) u q).2.trans
      ((point ∅ (hp q h) (hS q h)).2.1.trans (by norm_num))
  have hm : model S (strike r u) = model (S.erase r) (mask ∅ u) := by
    rw [model,← Finset.mul_prod_erase S _ hr,show strike r u r = 0 by simp [strike],
      sub_zero,one_mul]
    exact Finset.prod_congr rfl fun q hq => by
      rw [strike,if_neg (Finset.mem_erase.mp hq).1]
  have hl := bound (S := S.erase r) (fun q h => hp _ (Finset.mem_erase.mp h).2)
    (fun q h => hS q (Finset.mem_erase.mp h).2) ∅ u
  rw [hm,show model S (scale ∅) = ∏ q ∈ S, (1-scale ∅ q) from rfl,price,← Finset.mul_prod_erase S (fun q => 1 - scale ∅ q) hr,
    ← Finset.mul_prod_erase S (factor u) hr,mul_mul_mul_comm]
  change _ ≤ (1-scale ∅ r)*factor u r*(model (S.erase r) (scale ∅)*price (S.erase r) u) / _
  have hid : (1-scale ∅ r) * (r.totient:ℝ) = r-2 := by
    simp only [scale,Finset.notMem_empty,if_false,add_zero,Nat.totient_prime hp',
      Nat.cast_sub hp'.pos,Nat.cast_one]
    field_simp
    ring
  rw [div_le_div_iff₀ (by positivity) h2]
  have hm' := mul_le_mul_of_nonneg_right
    (hl.trans (le_mul_of_one_le_left (hn.trans hl) hf)) h2.le
  refine hm'.trans_eq ?_
  rw [← hid]
  ring

theorem marked (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hr : r ∈ S) (u : ℕ) :
    eval a.U (strike r u) / (r.totient:ℝ) ≤
      model S (scale ∅)*price S u / ((r:ℝ)-2) / (1-e) := by
  have hh (q) (hq : q ∈ S) : 0 ≤ scale R q ∧ scale R q < 1 := by
    have h := point R (hp q hq) (hS q hq)
    exact ⟨h.1,h.2.1.trans_lt (by norm_num)⟩
  have hs (q) (hq : q ∈ S) : 0 ≤ strike r u q ∧ strike r u q ≤ scale R q := by
    rw [strike]
    split
    · exact ⟨le_rfl,(hh q hq).1⟩
    exact smaller (Finset.empty_subset R) u q
  refine (div_le_div_of_nonneg_right (ScoreAffine.control ha hu he hh hs)
    (Nat.cast_nonneg _)).trans ?_
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (strike_model hp hS hr u) (sub_nonneg.mpr he.le)

end BPSW.ScoreMask

#check @BPSW.ScoreMask.uniform
#check @BPSW.ScoreMask.eff
#check @BPSW.ScoreMask.strike_model
#check @BPSW.ScoreMask.marked
#print axioms BPSW.ScoreMask.uniform
#print axioms BPSW.ScoreMask.eff
#print axioms BPSW.ScoreMask.strike_model
#print axioms BPSW.ScoreMask.marked
