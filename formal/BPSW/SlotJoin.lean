import BPSW.SlotReplace

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex BPSW.SlotReplace

namespace BPSW.SlotJoin


noncomputable def avg (j : ℕ) (H : Test) : Test :=
  fun l => (∑ i ∈ Finset.range j, H (merge i l)) / j

def first (P U : Weight) (j : ℕ) : Weight := if j = 1 then U else P

variable {m j : ℕ} (P U : Weight)

noncomputable def exchanged (m j : ℕ) (H : Test) :=
  ∑ i ∈ Finset.range j, (marked P (first P U j - U) m j i (part i H) -
    marked P (P - U) m (j+1) (i+1) (H ∘ merge i))

noncomputable def squares (m j : ℕ) (H : Test) :=
  ∑ i ∈ Finset.range j, marked P (SlotReplace.rem P U) m j i H

theorem collect (hm : 0 < m) (hj : 0 < j) (H : Test) :
    (∑ i ∈ Finset.range j, marked P P m (j+1) (i+1) (H ∘ merge i)) =
      pureSum P m (j+1) (avg j H) * j := by
  calc
    _ = ∑ i ∈ Finset.range j, pureSum P m (j+1) (H ∘ merge i) :=
      Finset.sum_congr rfl fun _ hi => insert_all P hm (Nat.succ_lt_succ (Finset.mem_range.mp hi)) _
    _ = _ := by
      unfold pureSum avg
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum,mul_assoc,div_mul_cancel₀ _ (by positivity)]
      rfl

theorem adjust (hm : 0 < m) (H : Test) (j : ℕ) :
    (∑ i ∈ Finset.range j, marked P (first P U j) m j i (part i H)) =
      pureSum (first P U j) m j H * Real.log m := by
  by_cases he : j = 1
  · subst j
    rw [← combine (first P U 1) hm H]
    simp only [Finset.sum_range_one]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h := ((mem hm).mp hl).1
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    rfl
  · simpa only [first,if_neg he] using combine P hm H j

private theorem sub (A B : Weight) (m j i : ℕ) (H : Test) :
    marked P (A-B) m j i H = marked P A m j i H - marked P B m j i H := by
  simp only [marked,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem raw (hm : 0 < m) (hj : 0 < j) (H : Test) :
    pureSum (first P U j) m j H * Real.log m - pureSum P m (j+1) (avg j H) * j =
      exchanged P U m j H + squares P U m j H := by
  rw [← adjust P U hm,← collect P hm hj,← Finset.sum_sub_distrib,exchanged,squares,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sub,sub,unfold_one P U hm (Finset.mem_range.mp hi)]
  ring

end BPSW.SlotJoin

#check @BPSW.SlotJoin.collect
#check @BPSW.SlotJoin.adjust
#check @BPSW.SlotJoin.raw
#print axioms BPSW.SlotJoin.collect
#print axioms BPSW.SlotJoin.adjust
#print axioms BPSW.SlotJoin.raw
