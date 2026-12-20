import BPSW.SieveAccess
import BPSW.SieveLower
import BPSW.HitRisk

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.MasterAverage BPSW.MasterBernoulli BPSW.HitDesign
open BPSW.SieveLower BPSW.SieveSample BPSW.SieveScreen

namespace BPSW.SieveRisk

variable {ι β : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)
    (I : Finset β) (f : β → ℕ) (u : β → ℝ)

/-- The coefficient of an entry can be charged only when the
squarefree part it requires divides the full sampled modulus. -/
noncomputable def cost (S : Finset ℕ) :=
  ∑ i ∈ I, if f i ∣ modulus S then u i else 0

noncomputable def mean :=
  ∑ i ∈ I, (f i : ℝ)^(-89/100:ℝ) * u i

theorem expected (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i) :
    expectation G.S G.p (cost I f u) ≤ mean I f u := by
  unfold expectation cost mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (SieveAccess.bound G (f i) (hf i hi)) (hu i hi))
  rw [chance,Finset.sum_mul,Finset.sum_filter]
  exact le_of_eq (Finset.sum_congr rfl fun S _ => by by_cases h : f i ∣ modulus S <;> simp [h])

theorem ample (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hm : mean I f u ≤ 1/100) (keep : Finset ℕ → Prop)
    (h : ∀ S ⊆ G.S, cost I f u S < 1 → keep S) :
    99/100 ≤ chance G.S G.p keep := by
  have hp (S) (_ : S ∈ G.S.powerset) : 0 ≤ cost I f u S := by
    refine Finset.sum_nonneg fun i hi => ?_
    split
    · exact hu i hi
    · exact le_rfl
  have hb : chance G.S G.p (fun _ => True) = 1 := by
    simpa [chance] using total G.S G.p
  have hh := HitRisk.restrict G.prob (fun _ => True) keep _ hp zero_lt_one
    (fun S hs => h S (Finset.mem_powerset.mp hs))
  rw [hb,div_one,show (fun S => True ∧ keep S) = keep by funext; simp] at hh
  linarith only [hh,(expected G I f u hf hu).trans hm]

/-- A single estimate under the original sampling law suffices
for all deletions, and for all classes chosen after the sample. -/
theorem event_bound {T : Finset ℕ} {P z E A L n Y : ℕ} {w : ℕ → ℝ} {K : ℝ}
    (hw : Raw T P w K) (hd : SievePaid.small ∣ d) (hz : 1 < z)
    (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hm : mean I f u ≤ 1/100)
    (hc : ∀ S ⊆ G.S, cost I f u S < 1 → S.card ≤ G.K →
      ∀ Q ⊆ S, Control T Q d P z E A L n Y w K) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine ample G I f u hf hu hm _ ?_
  intro S hs he hcard Q hq
  exact lists hw (fun p hp => G.highPrime p (hs (hq hp))) hd hz (hc S hs he hcard Q hq)

end BPSW.SieveRisk

#check @BPSW.SieveRisk.expected
#check @BPSW.SieveRisk.ample
#check @BPSW.SieveRisk.event_bound
#print axioms BPSW.SieveRisk.expected
#print axioms BPSW.SieveRisk.ample
#print axioms BPSW.SieveRisk.event_bound
