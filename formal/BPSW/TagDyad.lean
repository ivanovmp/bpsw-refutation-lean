import BPSW.TagChoice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagDyad


variable {a b z : ℕ}

theorem address (ha : 0 < a) (hz : 1 ≤ z) (hu : z < 2^b) (hd : a ∣ z) :
    Nat.log 2 a ∈ Finset.range b ∧ z/a ∈ Finset.Icc 1 (2^b/2^(Nat.log 2 a)) := by
  have hh := Nat.le_of_dvd hz hd
  have hl := Nat.pow_log_le_self 2 ha.ne'
  refine ⟨Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans_lt (hh.trans_lt hu))), Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr
      (by simpa using hh),?_⟩⟩
  exact (Nat.div_le_div_right hu.le).trans (Nat.div_le_div_left hl (by positivity))

def matchAt (a z y l : ℕ) := Nat.log 2 a = y ∧ a*l = z

theorem sum (ha : 0 < a) (hz : 1 ≤ z) (hu : z < 2^b) (G : ℕ → ℝ) :
    (if a ∣ z then G (z/a) else 0) =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), if matchAt a z y l then G l else 0 := by
  by_cases hd : a ∣ z
  · obtain ⟨hy,hl⟩ := address ha hz hu hd
    rw [if_pos hd,Finset.sum_eq_single_of_mem _ hy]
    · rw [Finset.sum_eq_single_of_mem _ hl]
      · exact (if_pos (show matchAt a z (Nat.log 2 a) (z/a) from ⟨rfl,Nat.mul_div_cancel' hd⟩)).symm
      intro l _ hn
      exact if_neg fun h => hn (Nat.eq_of_mul_eq_mul_left ha (h.2.trans (Nat.mul_div_cancel' hd).symm))
    intro y _ hn
    exact Finset.sum_eq_zero fun l _ => if_neg fun h => hn h.1.symm
  rw [if_neg hd]
  exact (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ =>
    if_neg fun h => hd ⟨l,h.2.symm⟩).symm

end BPSW.TagDyad

#check @BPSW.TagDyad.address
#check @BPSW.TagDyad.sum
#print axioms BPSW.TagDyad.address
#print axioms BPSW.TagDyad.sum
