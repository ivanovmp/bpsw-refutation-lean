import BPSW.SlotAxis

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis

namespace BPSW.SlotReplace


abbrev Test := List ℕ → ℝ
abbrev Weight := ℕ → ℝ

noncomputable def pureSum (P : Weight) (m j : ℕ) (H : Test) :=
  ∑ l ∈ rows m j, (l.map P).prod * H l

noncomputable def marked (P U : Weight) (m j i : ℕ) (H : Test) :=
  ∑ l ∈ rows m j, others P i l * U (entry i l) * H l

noncomputable def part (i : ℕ) (H : Test) : Test :=
  fun l => Real.log (entry i l) * H l

noncomputable def rem (P U : Weight) (a : ℕ) :=
  U a * Real.log a - ∑ d ∈ a.divisors, P d * U (a/d)

variable {m j i : ℕ} (P U : Weight)

theorem insert_all (hm : 0 < m) (hi : i < j) (H : Test) :
    marked P P m j i H = pureSum P m j H := by
  refine Finset.sum_congr rfl fun l h => ?_
  rw [restore P (hi.trans_eq ((mem hm).mp h).1.symm)]

theorem unfold_one (hm : 0 < m) (hi : i < j) (H : Test) :
    marked P U m j i (part i H) =
      marked P U m (j+1) (i+1) (H ∘ merge i) + marked P (rem P U) m j i H := by
  rw [marked,marked,marked,← sum_expand hm hi,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l h => ?_
  have hi' := hi.trans_eq ((mem hm).mp h).1.symm
  have he : (∑ d ∈ (entry i l).divisors,
      others P (i+1) (splitAtFactor d i l) * U (entry (i+1) (splitAtFactor d i l)) *
        (H ∘ merge i) (splitAtFactor d i l)) =
      others P i l * (∑ d ∈ (entry i l).divisors, P d * U (entry i l /d)) * H l := by
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [factor P U hi',Function.comp_apply,(expand hi' hd).2.2.1]
  rw [he,part,rem]
  ring

theorem combine (hm : 0 < m) (H : Test) (j : ℕ) :
    (∑ i ∈ Finset.range j, marked P P m j i (part i H)) =
      pureSum P m j H * Real.log m := by
  calc
    _ = ∑ i ∈ Finset.range j, pureSum P m j (part i H) :=
      Finset.sum_congr rfl fun _ hi => insert_all P hm (Finset.mem_range.mp hi) _
    _ = _ := by
      unfold pureSum part
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← Finset.mul_sum,← Finset.sum_mul,log_sum hm hl]
      ring

end BPSW.SlotReplace

#check @BPSW.SlotReplace.insert_all
#check @BPSW.SlotReplace.unfold_one
#check @BPSW.SlotReplace.combine
#print axioms BPSW.SlotReplace.insert_all
#print axioms BPSW.SlotReplace.unfold_one
#print axioms BPSW.SlotReplace.combine
