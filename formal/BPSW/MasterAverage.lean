import BPSW.MasterBernoulli
import BPSW.MasterThinning

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterAverage

open MasterBernoulli MasterThinning JointBernoulli
variable {ι : Type*}

noncomputable def chance (S : Finset ι) (p : ι → ℝ) (event : Finset ι → Prop) : ℝ :=
  ∑ A ∈ S.powerset.filter event, bernoulliWeight S p A

theorem chance_le {S : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (event : Finset ι → Prop) : chance S p event ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun A hA _ => positive hp A hA)).trans_eq (total S p)

theorem chance_thin (S : Finset ι) (p q : ι → ℝ) (event : Finset ι → Prop) :
    expectation S p (fun A => chance A q event) =
    chance S (fun i => p i * q i) event := by
  have hh (T : Finset ι) (f : ι → ℝ) :
      chance T f event = expectation T f (fun A => if event A then 1 else 0) := by
    simp [chance, expectation, Finset.sum_filter]
  simp only [hh, thin]

/-- Successful subsets carry the unrestricted weights. -/
theorem restrict_law {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (event : Finset ι → Prop) :
    DominatedThinning S (S.powerset.filter event) id p (bernoulliWeight S p) := by
  refine dominatedThinning_of_marginal_eq (Finset.filter_subset _ _)
    (fun _ h => Finset.mem_powerset.mp h) (positive hp) ?_
  intro J hJ
  have he : S.powerset.filter (fun A => id A = J) = {J} := by
    ext A
    simp only [Finset.mem_filter, id_eq, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hJ, h⟩⟩
  rw [he, Finset.sum_singleton]

noncomputable def masters (S : Finset ι) (q : ι → ℝ) (event : Finset ι → Prop)
    (k : ℕ) (θ : ℝ) : Finset (Finset ι) :=
  S.powerset.filter fun A => A.card ≤ k ∧ θ ≤ chance A q event

/-- A success lower bound under the marginal law yields positive
original weight on masters of bounded size and good conditional mass. -/
theorem good_mass (S : Finset ι) (p q : ι → ℝ) (event : Finset ι → Prop)
    (k : ℕ) {θ m : ℝ} (hθ : 0 ≤ θ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1)
    (h : θ + (∑ i ∈ S, p i) / ((k : ℝ) + 1) + m ≤
      chance S (fun i => p i * q i) event) :
    m ≤ ∑ A ∈ masters S q event k θ, bernoulliWeight S p A := by
  let g (A : Finset ι) := A.card ≤ k ∧ θ ≤ chance A q event
  have point (A : Finset ι) (hA : A ∈ S.powerset) :
      chance A q event ≤ θ + (A.card : ℝ) / ((k : ℝ)+1) + (if g A then 1 else 0) := by
    have hu := chance_le (S := A) (p := q)
      (fun i hi => hq i (Finset.mem_powerset.mp hA hi)) event
    by_cases hg : g A
    · rw [if_pos hg]
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg hg, add_zero]
    by_cases ht : A.card ≤ k
    · exact (le_of_not_ge (fun hh => hg ⟨ht, hh⟩)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hsize : (k : ℝ)+1 ≤ A.card := by exact_mod_cast Nat.lt_of_not_ge ht
      exact hu.trans ((one_le_div (by positivity)).mpr hsize |>.trans
        (le_add_of_nonneg_left hθ))
  have hh : expectation S p (fun A => chance A q event) ≤
      ∑ A ∈ S.powerset, (bernoulliWeight S p A * θ +
          bernoulliWeight S p A * A.card / ((k : ℝ)+1) +
          (if g A then bernoulliWeight S p A else 0)) := by
    refine Finset.sum_le_sum fun A hA => ?_
    simpa only [mul_add, mul_ite, mul_one, mul_zero, mul_div_assoc]
      using mul_le_mul_of_nonneg_left (point A hA) (positive hp A hA)
  rw [chance_thin, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    total, one_mul, ← Finset.sum_div, ← Finset.sum_filter] at hh
  have hc := mean_card S p
  unfold expectation at hc
  rw [hc] at hh
  exact le_of_add_le_add_left (h.trans hh)

end BPSW.MasterAverage
#check @BPSW.MasterAverage.chance_le
#print axioms BPSW.MasterAverage.chance_le
#check @BPSW.MasterAverage.chance_thin
#print axioms BPSW.MasterAverage.chance_thin
#check @BPSW.MasterAverage.restrict_law
#print axioms BPSW.MasterAverage.restrict_law
#check @BPSW.MasterAverage.good_mass
#print axioms BPSW.MasterAverage.good_mass
