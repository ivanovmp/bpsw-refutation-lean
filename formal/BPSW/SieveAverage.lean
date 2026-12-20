import BPSW.SieveReach
import BPSW.SieveDecay

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveRadical BPSW.SieveEnvelope BPSW.MasterBernoulli
open BPSW.MasterAverage BPSW.HitDesign

namespace BPSW.SieveAverage

def feasible (D n : ℕ) := 0 < n ∧ n ≤ D * modulus (required D n)^2

variable {ι β : Type*} [Fintype ι] {d D n : ℕ} (G : Pool ι d)

theorem expected (hd : SievePaid.small ∣ D) (hD : 0 < D) (hn : feasible D n) :
    expectation G.S G.p (cost D n) ≤ ((D:ℝ)/n)^(1/8:ℝ) := by
  let R := required D n
  have hp (W) (hw : W ∈ R.powerset) : 0 < modulus W :=
    Finset.prod_pos fun p h => (prime D n p (Finset.mem_powerset.mp hw h)).pos
  have hu (W) (_ : W ∈ R.powerset) : 0 ≤ g (R \ W) := pos D n W
  have hh := SieveRisk.expected G R.powerset modulus (fun W => g (R \ W)) hp hu
  rw [SieveReach.mean_eq] at hh
  refine le_trans ?_ (hh.trans (SieveDecay.product_le D n hD hn.1 hd hn.2))
  refine Finset.sum_le_sum fun S hs => ?_
  exact mul_le_mul_of_nonneg_left (SieveReach.dominate D n S) (positive G.prob S hs)

noncomputable def totalCost (D : ℕ) (I : Finset β) (f : β → ℕ)
    (u : β → ℝ) (S : Finset ℕ) :=
  ∑ i ∈ I, cost D (f i) S * u i

noncomputable def budget (D : ℕ) (I : Finset β) (f : β → ℕ) (u : β → ℝ) :=
  ∑ i ∈ I, ((D:ℝ)/(f i))^(1/8:ℝ) * u i

variable (I : Finset β) (f : β → ℕ) (u : β → ℝ)

theorem average (hd : SievePaid.small ∣ D) (hD : 0 < D)
    (hf : ∀ i ∈ I, feasible D (f i)) (hu : ∀ i ∈ I, 0 ≤ u i) :
    expectation G.S G.p (totalCost D I f u) ≤ budget D I f u := by
  unfold expectation totalCost budget
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (expected G hd hD (hf i hi)) (hu i hi))
  rw [expectation,Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm)

/-- Intermediate and bad high conductors may be indexed by different
sets. No stochastic independence between the two charges is needed. -/
theorem simultaneous {γ : Type*} (B : Finset γ) (v : γ → ℕ) (Z : ℝ)
    (hd : SievePaid.small ∣ D) (hD : 0 < D)
    (hf : ∀ i ∈ I, feasible D (f i)) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hv : ∀ j ∈ B, feasible D (v j)) (hz : 0 ≤ Z)
    (hm : budget D I f u + budget D B v (fun _ => Z) ≤ 1/100)
    (keep : Finset ℕ → Prop)
    (h : ∀ S ⊆ G.S, totalCost D I f u S < 1 →
      (∀ j ∈ B, Z * cost D (v j) S < 1) → keep S) :
    99/100 ≤ chance G.S G.p keep := by
  let a := totalCost D I f u
  let b := totalCost D B v (fun _ => Z)
  have hp (S) : 0 ≤ a S :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pos _ _ _) (hu i hi)
  have hn (S) (j) (_ : j ∈ B) : 0 ≤ cost D (v j) S * Z := mul_nonneg (pos _ _ _) hz
  have hb (S) : 0 ≤ b S := Finset.sum_nonneg (hn S)
  have hmean : expectation G.S G.p (fun S => a S + b S) ≤ 1 / 100 := by
    refine le_trans ?_ ((add_le_add (average G I f u hd hD hf hu)
      (average G B v (fun _ => Z) hd hD hv (fun _ _ => hz))).trans hm)
    simp only [expectation,mul_add,Finset.sum_add_distrib,a,b,le_refl]
  have hu' : chance G.S G.p (fun _ => True) = 1 := by
    simpa [chance] using total G.S G.p
  have hh (S) (hs : S ∈ G.S.powerset) (he : a S + b S < 1) : keep S := by
    refine h S (Finset.mem_powerset.mp hs) ((le_add_of_nonneg_right (hb S)).trans_lt he) ?_
    intro j hj
    rw [mul_comm]
    exact (Finset.single_le_sum (hn S) hj).trans_lt ((le_add_of_nonneg_left (hp S)).trans_lt he)
  have hres := HitRisk.restrict G.prob (fun _ => True) keep (fun S => a S + b S)
    (fun S _ => add_nonneg (hp S) (hb S)) zero_lt_one hh
  rw [hu',div_one,show (fun S => True ∧ keep S) = keep by funext; simp] at hres
  linarith only [hmean,hres]

end BPSW.SieveAverage

#check @BPSW.SieveAverage.expected
#check @BPSW.SieveAverage.average
#check @BPSW.SieveAverage.simultaneous
#print axioms BPSW.SieveAverage.expected
#print axioms BPSW.SieveAverage.average
#print axioms BPSW.SieveAverage.simultaneous
