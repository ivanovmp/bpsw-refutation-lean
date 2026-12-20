import BPSW.MinorRealEvent
import BPSW.MinorRepresentative
import BPSW.MinorFrequency

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDiscrepancy


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorModel
open BPSW.MinorAgreement BPSW.MinorEnvironment BPSW.MinorVisitedPrimes
open BPSW.MinorRoot BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorNormal
open BPSW.MinorPlace BPSW.MinorPower

open BPSW.MinorRealEvent BPSW.MinorRepresentative BPSW.MinorFrequency

noncomputable def count (d : Data) (W : Finset (Site d)) (f : ℕ → MinorLine.Vec) :=
  ((roots (U d) d.V).filter fun g =>
    (∀ a ∈ W, zone d g a) ∧ lines (support W) f g.1 (c g)).card

variable {d : Data} {z : Sample d}

private theorem joint {α γ : Type} (G : Finset γ) (D : γ → Finset α)
    (W : Finset α) (F : γ → Prop) [DecidablePred F]
    (h : ∀ g ∈ G, W ⊆ D g ↔ F g) :
    jointCount G D W = (G.filter F).card := by
  unfold jointCount
  exact congrArg Finset.card (Finset.filter_congr h)

theorem tally_eq (hz : z ∈ samples d) {w : Choice d}
    (hw : agree (visitsOf d.r z) w) {f : ℕ → MinorLine.Vec}
    (hf : represents (visitsOf d.r z) w f) :
    tally 8000 d.b d.y d.i d.L d.V d.r z = count d (visitsOf d.r z) f := by
  refine joint (roots (U d) d.V) (realSet d) (visitsOf d.r z)
    (fun g => (∀ a ∈ visitsOf d.r z, zone d g a) ∧ lines (support (visitsOf d.r z)) f g.1 (c g)) ?_
  intro g hg
  rw [both hg (points hz),complete,lines_iff d.hf hw hf
    (row_primitive (limits d).1 (limits d).2 hg)]

theorem empty (hz : z ∈ samples d) (hw : ¬∃ w, agree (visitsOf d.r z) w) :
    tally 8000 d.b d.y d.i d.L d.V d.r z = 0 := by
  have hh := joint (roots (U d) d.V) (realSet d) (visitsOf d.r z) (fun _ => False)
    (fun g hg => iff_false_intro fun hs => hw ⟨_,((both hg (points hz)).mp hs).2⟩)
  simp only [Finset.filter_false,Finset.card_empty] at hh
  exact hh

def Estimate (d : Data) (κ : ℝ) :=
  ∀ W : Finset (Site d), W ⊆ base d.I d.P (width d.b+1) (Z d) →
    W.card ≤ 2*n d.b → (∏ p ∈ support W, p) ≤ 2^((n d.b)^2) →
    ∀ f : ℕ → MinorLine.Vec, (∀ p ∈ support W, primitive (f p)) →
    |(count d W f:ℝ) - ((U d:ℝ)*d.V)*κ*(volume d W*density W)| ≤ ((U d:ℝ)*d.V)*cost d

theorem accuracy {κ : ℝ} (h : Estimate d κ) : Close d κ (freq d) := by
  intro z hz
  by_cases hw : ∃ w, agree (visitsOf d.r z) w
  · obtain ⟨w,hw⟩ := hw
    have hs := points hz
    obtain ⟨f,hf⟩ := MinorRepresentative.choose hw fun _ ha =>
      (Finset.mem_filter.mp (hs ha)).2.2
    have hc : (visitsOf d.r z).card ≤ 2*n d.b := by
      apply le_trans (MinorVisits.count _ _ _)
      have := (MinorCase.len d).2
      omega
    have hp := MinorVisitedPrimes.bound d.hf (visitsOf d.r z)
      (by rw [MinorCase.size]; exact d.short : 2*(width d.b+1)*MinorBand.R 8000 d.b d.I ≤ n d.b) hc
    rw [tally_eq hz hw hf,with_choice d hw]
    exact h _ hs hc hp f (fun p h => (hf p h).1)
  rw [empty hz hw,without_choice d hw,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  unfold cost
  positivity

theorem not_correct_ss (ha : ∀ d, ∃ κ, 0 ≤ κ ∧ κ ≤ 1 ∧ Estimate d κ)
    (he : ∀ d, Energy d) : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  refine MinorModel.not_correct_ss (fun d => ?_) he
  obtain ⟨κ,h0,h1,h⟩ := ha d
  exact ⟨κ,h0,h1,accuracy h⟩

end BPSW.MinorDiscrepancy

#check @BPSW.MinorDiscrepancy.tally_eq
#check @BPSW.MinorDiscrepancy.empty
#check @BPSW.MinorDiscrepancy.accuracy
#check @BPSW.MinorDiscrepancy.not_correct_ss
#print axioms BPSW.MinorDiscrepancy.tally_eq
#print axioms BPSW.MinorDiscrepancy.empty
#print axioms BPSW.MinorDiscrepancy.accuracy
#print axioms BPSW.MinorDiscrepancy.not_correct_ss
