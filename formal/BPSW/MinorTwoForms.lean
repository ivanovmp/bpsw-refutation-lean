import BPSW.MinorEdgeSplit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorTwoForms


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorSix BPSW.MinorPairPrice BPSW.MinorEdgeSplit

variable {d : Data} {t : Point} {k : Edge d → ℝ} {u v F : ℝ} {a b : Edge d → Choice d → ℂ}

theorem reverse_weight (hk : ∀ e, k (rev e) = k e) :
    weight (links d t) k (a ∘ rev) = weight (links d t) k a := by
  refine Finset.sum_bij' (fun e _ => rev e) (fun e _ => rev e)
    (fun _ h => reverse.mpr h) (fun _ h => reverse.mpr h)
    (fun _ _ => rev_rev _) (fun _ _ => rev_rev _) ?_
  intro e _
  simp only [Function.comp_apply,hk]

theorem reverse_limits (hk : ∀ e, k (rev e) = k e)
    (h : Limits (links d t) k u v F a b) :
    Limits (links d t) k u v F (a ∘ rev) (b ∘ rev) := by
  rw [Limits,reverse_weight hk,reverse_weight hk]
  exact h

def OneSide (d : Data) (t : Point) (f : Family d) :=
  Limits (links d t) (sharp d) ((d.b:ℝ)^62) 1
    (MinorOrbit.size (graph d t) f) (firstPart d f) (restPart d f) ∧
  Limits (links d t) (rough d) ((d.b:ℝ)^62) ((d.b:ℝ)^193)
    (MinorOrbit.size (graph d t) f) (firstPart d f) (restPart d f)

def Gram (d : Data) :=
  ∀ t ∈ grid (res d), ∀ f g, Good d t f → Good d t g →
    ‖clean d t f g‖^2 * (d.b:ℝ)^56 ≤
      MinorOrbit.size (graph d t) f * MinorOrbit.size (graph d t) g

def Rows (d : Data) :=
  ∀ t ∈ grid (res d), ∀ f, Good d t f → OneSide d t f

theorem residual {f g : Family d} (hf : OneSide d t f) (hg : OneSide d t g) :
    ‖marked d t f g‖^2*(d.b:ℝ)^56 ≤
      MinorOrbit.size (graph d t) f * MinorOrbit.size (graph d t) g := by
  have hb : 2 ≤ d.b := le_trans (by decide) d.hb
  exact MinorSix.bound (by exact_mod_cast hb : (2:ℝ) ≤ d.b)
    (fun e _ => (MinorEdgeWeights.nonneg d e).1)
    (fun e _ => (MinorEdgeWeights.nonneg d e).2)
    (fun _ he => MinorEdgeWeights.major he)
    hf.1 (reverse_limits (exact_rev d) hg.1) hf.2 (reverse_limits (rough_rev d) hg.2)

theorem step (hr : Rows d) (hg : Gram d) : Step d := by
  intro t ht j hj
  have h1 := good d t (show j+1 ≤ l d+1 from hj)
  have h2 := good d t (show j ≤ l d+1 by omega)
  exact ⟨_,_,MinorEdgeSplit.identity h1 h2,hg t ht _ _ h1 h2,
    residual (hr t ht _ h1) (hr t ht _ h2)⟩

theorem not_correct_ss (hr : ∀ d, Rows d) (hg : ∀ d, Gram d) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorNetwork.not_correct_ss fun d => step (hr d) (hg d)

end BPSW.MinorTwoForms

#check @BPSW.MinorTwoForms.reverse_weight
#check @BPSW.MinorTwoForms.reverse_limits
#check @BPSW.MinorTwoForms.residual
#check @BPSW.MinorTwoForms.step
#check @BPSW.MinorTwoForms.not_correct_ss
#print axioms BPSW.MinorTwoForms.reverse_weight
#print axioms BPSW.MinorTwoForms.reverse_limits
#print axioms BPSW.MinorTwoForms.residual
#print axioms BPSW.MinorTwoForms.step
#print axioms BPSW.MinorTwoForms.not_correct_ss
