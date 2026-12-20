import BPSW.ArcSchur
import BPSW.ArcFold
import BPSW.ArcSums
import BPSW.ArcDegree

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcBad


open BPSW.ArcSplit BPSW.PairFiber BPSW.ArcSums
variable {G : ℕ} [NeZero G] {Y L X : ℕ} {R : ℝ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

theorem bound (U : Finset (ZMod G)) (hY : 0 < Y) (hL : 1 ≤ L)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (hf : ∑ l ∈ Finset.Icc 1 X, (F S T D B 1 l)^2 ≤ R) :
    ‖total U Y (bad A) S T D B‖ ≤ 4*(Y:ℝ)^2/L * (3 * ((U.card : ℝ) / G) * R) := by
  have hr : 0 ≤ R := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hf
  have hc := PairCount.bound hL (Y := Y) (A := A) fun a h' =>
    ⟨hY.trans_le (ha a h').1,(ha a h').2⟩
  let J := Finset.Icc 1 X
  let f := F S T D B 1
  have hh (x : ℕ × ℕ) (hx : x ∈ bad A) :
      ‖value U Y S T D B x.1 x.2‖ ≤ 3 * ((U.card : ℝ) / G) * R := by
    obtain ⟨hl,hu⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    rw [ArcFold.value U Y x.1 x.2 D B h]
    refine ArcSchur.bound U f ?_ ?_ hf
    · exact fun l _ => ArcDegree.sum_right J (1+l) (fun _ => (f l)^2) hY (ha _ hl).1 (sq_nonneg _)
    · exact fun r _ => ArcDegree.sum_left J (1+r) (fun _ => (f r)^2) hY (ha _ hu).1 (sq_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end BPSW.ArcBad

#check @BPSW.ArcBad.bound
#print axioms BPSW.ArcBad.bound
