import BPSW.MixTest
import BPSW.WordProject

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli BPSW.MixPair BPSW.MixTest

namespace BPSW.MixSuccess

variable {ι β κ : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {R : ℕ → ℕ}
    {T : Finset ℕ} {m J L H : ℕ}
    {r : ∀ a, ℕ → (ZMod (R a))ˣ}

structure Input (P : Population ι l d) (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (T : Finset ℕ) (m J : ℕ) where
  D : Finset (ℕ × ℕ)
  C : ℕ → ℕ
  t : ℕ → ℝ
  pos : ∀ j ∈ Finset.Ioc m J, 0 < t j
  lt : m < J
  max : J ≤ P.qmax
  card : ∀ j ∈ Finset.Ioc m J, ∀ b ∈ T, (bucket R J j b).card ≤ C j
  reg : ∀ j ∈ Finset.Ioc m J, regular r P T J j D

variable (U : Input P r T m J)

noncomputable def fee (j : ℕ) : ℝ :=
  ((T.card : ℝ) * T.card) *
    (((U.C j : ℝ) * U.C j) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s)) / U.t j

def valid (a : Finset β) : Prop :=
  ∀ j ∈ Finset.Ioc m J, ((pairs P r T J j a).card : ℝ) ≤ U.t j

theorem success (base : Finset β → Prop) :
    chance M P.p base - (∑ j ∈ Finset.Ioc m J, fee U j) ≤
      chance M P.p (fun a => base a ∧ valid U a) := by
  let I := Finset.Ioc m J
  let bad (j : ↥I) (a : Finset β) := U.t j.val ≤ ((pairs P r T J j.val a).card : ℝ)
  rw [← Finset.sum_coe_sort I (fee U)]
  refine WordGap.remove P.prob base _ bad _ ?_ ?_
  · intro a _ _ hn
    by_contra hb
    apply hn
    intro j hj
    exact le_of_not_ge (fun h => hb ⟨⟨j,hj⟩,h⟩)
  · intro j
    have hj := Finset.mem_Ioc.mp j.property
    have hh : chance M P.p (fun a => base a ∧ bad j a) ≤ chance M P.p (bad j) := by
      unfold chance
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1,ha.2.2⟩
      · intro a ha _
        exact MasterBernoulli.positive P.prob a (Finset.mem_filter.mp ha).1
    exact hh.trans (price P r T (Nat.zero_le m |>.trans_lt hj.1) (hj.2.trans U.max)
      (U.card j.val j.property) (U.pos j.val j.property))

/-- The probability and the deterministic loss are separate. At the
largest order layer, a threshold one in the former leaves only the
exceptional pairs and costs at most one extra inside the square root. -/
noncomputable def loss (L H : ℕ) {a : Finset β} (c : Cut P a) : ℝ :=
  ∑ j ∈ Finset.Ioc m J, (size c L H J j : ℝ) * Real.sqrt (U.D.card + U.t j)

def both (L H : ℕ) (a : Finset β) : Prop :=
  WordGap.gap P L H a ∧
  ∀ (c : Cut P a) (ε : ℝ) (z : ℕ), 0 ≤ ε → ε ≤ c.δ → (J : ℝ)^2 * ε ≤ c.δ →
    loss U L H c ≤ z → test r c T m H z ε

theorem combine {a : Finset β} (hg : WordGap.gap P L H a) (hv : valid U a) :
    both U L H a :=
  ⟨hg,fun c _ _ he he' hs hcost =>
    of_pairs r c hg he he' hs U.lt U.reg U.t hv hcost⟩

/-- The probability needed by MasterExperiment after forgetting all
private coins. Every condition in the two tests uses the same draw. -/
theorem project [Nonempty ι] [Fintype κ] {A : κ → Band P}
    (hc : WordGap.covers A L H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a)
    (event : Finset ℕ → Prop)
    (h : ∀ a ∈ M.powerset, base a → both U L H a → event (WordLabels.high l a)) :
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) - (∑ j ∈ Finset.Ioc m J, fee U j) ≤
      chance l.S (fun i => P.p (l.tag i)) event := by
  have he := WordGap.success hc base ht
  have hm := success U (fun a => base a ∧ WordGap.gap P L H a)
  refine ((sub_le_sub he le_rfl).trans hm).trans ?_
  exact WordProject.chance_le_high l P.p P.prob _ event
    (fun a ha hg => h a ha hg.1.1 (combine U hg.1.2 hg.2))

end BPSW.MixSuccess

#check @BPSW.MixSuccess.success
#check @BPSW.MixSuccess.combine
#check @BPSW.MixSuccess.project
#print axioms BPSW.MixSuccess.success
#print axioms BPSW.MixSuccess.combine
#print axioms BPSW.MixSuccess.project
