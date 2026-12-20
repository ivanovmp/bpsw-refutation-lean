import BPSW.ArcSplit
import BPSW.PairEnergy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcSums


open BPSW.ArcSplit BPSW.PairOverlap
variable {G : ℕ} [NeZero G] {Y : ℕ} {A S T : Finset ℕ} {D B : ℕ → ℝ}

noncomputable def total (U : Finset (ZMod G)) (Y : ℕ) (E : Finset (ℕ × ℕ))
    (S T : Finset ℕ) (D B : ℕ → ℝ) :=
  ∑ x ∈ E, value U Y S T D B x.1 x.2

def bad (A : Finset ℕ) := (A ×ˢ A).filter fun x => ¬ x.1.Coprime x.2

theorem split (U : Finset (ZMod G)) (D B : ℕ → ℝ) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    (PairEnergy.main A S T D B : ℂ) =
      total U Y (A ×ˢ A) S T D B - total U Y (bad A) S T D B +
        total (Finset.univ \ U) Y (good A) S T D B := by
  have he : total U Y (good A) S T D B + total U Y (bad A) S T D B =
      total U Y (A ×ˢ A) S T D B := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← he,add_sub_cancel_right,total,total,← Finset.sum_add_distrib,PairEnergy.main,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
  exact (ArcSplit.split U D B (ha _ hl) (ha _ hr) h hG).symm

theorem bound (U : Finset (ZMod G)) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    PairEnergy.main A S T D B ≤
      ‖total U Y (A ×ˢ A) S T D B‖ + ‖total U Y (bad A) S T D B‖ +
      ‖total (Finset.univ \ U) Y (good A) S T D B‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,split U D B ha h hG]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

end BPSW.ArcSums

#check @BPSW.ArcSums.split
#check @BPSW.ArcSums.bound
#print axioms BPSW.ArcSums.split
#print axioms BPSW.ArcSums.bound
