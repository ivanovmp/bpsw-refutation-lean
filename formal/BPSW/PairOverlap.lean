import BPSW.PairCount
import BPSW.PairFiber

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairOverlap


open BPSW.PairFiber

def good (A : Finset ℕ) := (A ×ˢ A).filter fun x => x.1.Coprime x.2

noncomputable def off (A : Finset ℕ) (J : ℕ) (U : ℕ → ℕ → ℝ) :=
  ∑ x ∈ good A, ∑ l ∈ Finset.Icc 1 J, U x.1 l * U x.2 l

variable {A : Finset ℕ} {Y L J : ℕ} {U : ℕ → ℕ → ℝ} {M : ℝ}

theorem bound (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p)
    (hM : 0 ≤ M) (hu : ∀ a ∈ A, (∑ l ∈ Finset.Icc 1 J, (U a l)^2) ≤ M) :
    |(∑ l ∈ Finset.Icc 1 J, (∑ a ∈ A, U a l)^2) - off A J U| ≤ 4*(Y:ℝ)^2/L * M := by
  let V (x : ℕ × ℕ) := ∑ l ∈ Finset.Icc 1 J, U x.1 l * U x.2 l
  let bad := (A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)
  have he : (∑ l ∈ Finset.Icc 1 J, (∑ a ∈ A, U a l)^2) = ∑ x ∈ A ×ˢ A, V x := by
    unfold V
    rw [Finset.sum_comm (s := A ×ˢ A)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sq,Finset.sum_product,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hx : (∑ x ∈ good A, V x) + (∑ x ∈ bad, V x) = ∑ x ∈ A ×ˢ A, V x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hv (x : ℕ × ℕ) (h : x ∈ bad) : |V x| ≤ M := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    have hh (l : ℕ) : |U x.1 l * U x.2 l| ≤ ((U x.1 l)^2 + (U x.2 l)^2)/2 := by
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (U x.1 l + U x.2 l)],
        by linarith only [sq_nonneg (U x.1 l - U x.2 l)]⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hh l).trans ?_)
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [hu _ ha,hu _ hb]
  rw [he,← hx,show off A J U = ∑ x ∈ good A, V x from rfl,add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (PairCount.bound hL hA) hM

end BPSW.PairOverlap

#check @BPSW.PairOverlap.bound
#print axioms BPSW.PairOverlap.bound
