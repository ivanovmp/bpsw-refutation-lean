import BPSW.ShortHarmonic
import BPSW.ShortCount

set_option Elab.async false
set_option maxHeartbeats 540000
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.ShortJoin BPSW.ShortTail BPSW.ShortRange
open BPSW.ShortCount BPSW.MasterCrt

namespace BPSW.ShortSieve

theorem uniform (z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ) (hp : Primes S)
    (hs : ∀ i ∈ S, i ≤ z) (r : ℕ) (hr : Even r)
    (g : ℕ → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2 ∧ g i ≤ 3/i) :
    ∃ a : Pack S (z^(2*r+4)) z, Valid a ∧ Error a g (fee r) := by
  refine build z hz S (fun i hi => ⟨(hp i hi).one_lt,hs i hi⟩) r hr g
    (fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩) ?_
  intro y hy A ha h
  have hh := ShortHarmonic.bound A y hy (fun i hi => ⟨hp i (ha hi),h i hi⟩)
  calc
    _ ≤ ∑ i ∈ A, 3 * (1/(i:ℝ)) := Finset.sum_le_sum fun i hi => by
      rw [← mul_div_assoc,mul_one]
      exact (hg i (ha hi)).2.2
    _ ≤ 36 := by rw [← Finset.mul_sum]; linarith

variable {α : Type*} {M z : ℕ} {S : Finset ℕ} {g : ℕ → ℝ} {e m : ℝ}

noncomputable def err (A : Family) (v : Finset ℕ → ℝ) (g : ℕ → ℝ) (m : ℝ) :=
  ∑ U ∈ A, |v U - m * ∏ i ∈ U, g i|

theorem estimate (a : Pack S M z) (ha : Valid a) (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hm : 0 ≤ m)
    (X : Finset α) (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) (F : α → Finset ℕ) :
    m * ((1-e) * model S g) - err (lower a) (price X w F) g m ≤ count X w F S ∧
    count X w F S ≤ m * (model S g / (1-e)) + err a.U (price X w F) g m := by
  obtain ⟨hl,_,_,hh⟩ := controls a (ha g hg) hu he
  obtain ⟨hlo,hhi⟩ := envelope a ha X w hw F
  have hb (A : Family) := abs_le.mp (discrepancy A (price X w F) g m)
  unfold err
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hm,(hb (lower a)).1,hlo]
  · linarith only [mul_le_mul_of_nonneg_left hh hm,(hb a.U).2,hhi]

end BPSW.ShortSieve

#check @BPSW.ShortSieve.uniform
#check @BPSW.ShortSieve.estimate
#print axioms BPSW.ShortSieve.uniform
#print axioms BPSW.ShortSieve.estimate
