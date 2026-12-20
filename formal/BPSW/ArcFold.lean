import BPSW.ArcSplit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcFold


open BPSW.PairFiber

variable {S T : Finset ℕ} {X : ℕ}

theorem sum (D B : ℕ → ℝ) (g : ℕ → ℂ) (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    (∑ u ∈ S, ∑ v ∈ T, g (u*v) * ↑(D u * B v)) =
      ∑ l ∈ Finset.Icc 1 X, g (1+l) * ↑(F S T D B 1 l) := by
  simp only [F,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hl,hh⟩ := h u hu v hv
  have ht : u*v-1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Finset.sum_eq_single_of_mem _ ht]
  · simp only [one_mul,show 1+(u*v-1)=u*v by omega,ite_true]
  intro l _ hn
  simp only [one_mul,if_neg (by omega : u*v ≠ 1+l),Complex.ofReal_zero,mul_zero]

theorem value {G : ℕ} [NeZero G] (U : Finset (ZMod G)) (Y a b : ℕ) (D B : ℕ → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    ArcSplit.value U Y S T D B a b =
      ∑ l ∈ Finset.Icc 1 X, ∑ r ∈ Finset.Icc 1 X, ArcSplit.entry U Y a b (1+l) (1+r) *
        (↑(F S T D B 1 l) * ↑(F S T D B 1 r)) := by
  let E := ArcSplit.entry U Y a b
  let H (M : ℕ) := ∑ r ∈ S, ∑ s ∈ T, E M (r*s) * ↑(D r*B s)
  refine Eq.trans ?_ ((sum D B H h).trans ?_)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold H
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.ofReal_mul,mul_comm (↑(D u * B v):ℂ),← mul_assoc]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold H
  rw [sum D B (E (1+l)) h,Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [mul_assoc,mul_comm (↑(F S T D B 1 r):ℂ)]

end BPSW.ArcFold

#check @BPSW.ArcFold.sum
#check @BPSW.ArcFold.value
#print axioms BPSW.ArcFold.sum
#print axioms BPSW.ArcFold.value
