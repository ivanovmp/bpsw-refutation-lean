import BPSW.SlotSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution BPSW.SlotJoin BPSW.SlotTelescoping BPSW.SlotIndex

namespace BPSW.ShiftLayer


noncomputable def front (P U : Weight) (m j : ℕ) (H : Test) :=
  (∑ i ∈ Finset.range j, marked P (first P U j - U) m j i (part i H)) *
    (SlotTelescoping.norm m j / Real.log m)

noncomputable def back (P U : Weight) (m j : ℕ) (H : Test) :=
  (∑ i ∈ Finset.range j, marked P (P - U) m (j+1) (i+1) (H ∘ merge i)) *
    (SlotTelescoping.norm m j / Real.log m)

variable {n : ℕ}

theorem translate (hn : 1 ≤ n) (f : ℕ → ℝ) (hf : f 1 = 0) :
    (∑ j ∈ Finset.Ico 1 n, f j) =
    ∑ j ∈ Finset.Ico 1 n, if j+1 < n then f (j+1) else 0 := by
  let g (j : ℕ) := if j < n then f j else 0
  have he := Finset.sum_Ico_sub g hn
  rw [Finset.sum_sub_distrib] at he
  have h : (∑ j ∈ Finset.Ico 1 n, g j) = ∑ j ∈ Finset.Ico 1 n, f j :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_Ico.mp hj).2
  rw [h,show g n = 0 by simp [g],show g 1 = 0 by simp [g,hf],sub_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem levels (P U : Weight) (m : ℕ) (e : ℝ) (g : ℕ → Test) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, V P U e g m j) =
      ∑ j ∈ Finset.Ico 1 n, ((if j+1 < n then front P U m (j+1) (level e g (j+1)) else 0)
          - back P U m j (level e g j)) := by
  have h (j : ℕ) : V P U e g m j =
      front P U m j (level e g j) - back P U m j (level e g j) := by
    rw [V,exchanged,Finset.sum_sub_distrib,sub_mul,front,back]
  simp only [h,Finset.sum_sub_distrib]
  rw [translate hn (fun j => front P U m j (level e g j)) (by simp [front,first,marked])]

end BPSW.ShiftLayer

#check @BPSW.ShiftLayer.translate
#check @BPSW.ShiftLayer.levels
#print axioms BPSW.ShiftLayer.translate
#print axioms BPSW.ShiftLayer.levels
