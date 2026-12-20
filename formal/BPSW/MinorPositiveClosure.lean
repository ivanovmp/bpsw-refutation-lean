import BPSW.MinorPositive
import BPSW.MinorTwoForms
import BPSW.MinorResidualPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPositiveClosure


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorTwoForms

structure Counts (d : Data) (t : Point) : Prop where
  base0 : Plain d t (sharp d) 1
  base1 : Plain d t (rough d) (15*(d.b:ℝ)^192)
  mark0 : Marked d t (sharp d) (2/(↑(width d.b+1:ℕ):ℝ)^8000)
  mark1 : Marked d t (rough d) (210/(d.b:ℝ)^258)

theorem rows {d : Data} (h : ∀ t ∈ grid (res d), Counts d t) : Rows d := by
  intro t ht f hf
  have hk (e) (_ : e ∈ links d t) := (MinorEdgeWeights.nonneg d e).1
  have hl (e) (_ : e ∈ links d t) := (MinorEdgeWeights.nonneg d e).2
  have hm : d.b < (width d.b+1)^100 := by
    rw [MinorCase.size]
    exact (MinorPower.sizes (le_trans (by decide) d.hb : 2^14 ≤ d.b)).2.2.1
  have hs := MinorDecay.nonneg (graph d t) f
  have hc := h t ht
  exact ⟨MinorResidualPrice.low d.hb hm hs (first_weight hk hc.base0 f)
    (tail_weight hk hc.mark0 (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hf),
    MinorResidualPrice.high d.hb hs (first_weight hl hc.base1 f)
    (tail_weight hl hc.mark1 (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hf)⟩

theorem not_correct_ss (hr : ∀ d t, t ∈ grid (res d) → Counts d t)
    (hg : ∀ d, Gram d) : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorTwoForms.not_correct_ss (fun d => rows (hr d)) hg

end BPSW.MinorPositiveClosure

#check @BPSW.MinorPositiveClosure.rows
#check @BPSW.MinorPositiveClosure.not_correct_ss
#print axioms BPSW.MinorPositiveClosure.rows
#print axioms BPSW.MinorPositiveClosure.not_correct_ss
