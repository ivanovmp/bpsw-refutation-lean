import BPSW.PairTorsion
import BPSW.HitRisk
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterAverage BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.PairMoment

/-- Mean logarithmic cost, counting each ordered distinct pair with its
joint inclusion probability. -/
noncomputable def cost (S : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ r ∈ S, ∑ s ∈ S.erase r,
    p r * p s * Real.log (Nat.gcd (r - 1) (s - 1) : ℕ)

private theorem pairs_pos (a : Finset ℕ) (ha : ∀ r ∈ a, 1 < r) :
    0 < PairTorsion.pairs a :=
  Finset.prod_pos fun r hr => Finset.prod_pos fun s _ =>
    Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))

private theorem log_pairs_eq (a : Finset ℕ) (ha : ∀ r ∈ a, 1 < r) :
    Real.log (PairTorsion.pairs a) =
      ∑ r ∈ a, ∑ s ∈ a.erase r, Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) := by
  unfold PairTorsion.pairs
  simp only [Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro r hr
    exact Real.log_prod fun s _ => by
      exact_mod_cast (Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))).ne'
  · intro r hr
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact_mod_cast (Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))).ne'

private theorem log_pairs_eq_indicators (S a : Finset ℕ) (ha : a ⊆ S)
    (hS : ∀ r ∈ S, 1 < r) :
    Real.log (PairTorsion.pairs a) = ∑ r ∈ S, ∑ s ∈ S.erase r,
      if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0 := by
  have hFilter : S.filter (fun r => r ∈ a) = a := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨ha hr, hr⟩⟩
  have hErase (r : ℕ) : (S.erase r).filter (fun s => s ∈ a) = a.erase r := by
    rw [Finset.filter_erase, hFilter]
  have hIndicator (r : ℕ) :
      (∑ s ∈ S.erase r, if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) =
        if r ∈ a then ∑ s ∈ a.erase r, Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0 := by
    by_cases hr : r ∈ a
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hr, true_and,
        if_true, ← Finset.sum_filter, hErase]
    · simp [Finset.insert_subset_iff, hr]
  simp_rw [hIndicator]
  rw [← Finset.sum_filter, hFilter, log_pairs_eq a (fun r hr => hS r (ha hr))]

/-- The expected logarithm is the sum of the costs of distinct pairs. -/
theorem expected (S : Finset ℕ) (p : ℕ → ℝ) (hS : ∀ r ∈ S, 1 < r) :
    expectation S p (fun a => Real.log (PairTorsion.pairs a)) = cost S p := by
  unfold expectation cost
  calc
    _ = ∑ a ∈ S.powerset, bernoulliWeight S p a * (∑ r ∈ S, ∑ s ∈ S.erase r,
        if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) := by
      exact Finset.sum_congr rfl fun a ha => by
        simp only [log_pairs_eq_indicators S a (Finset.mem_powerset.mp ha) hS]
    _ = ∑ r ∈ S, ∑ s ∈ S.erase r, ∑ a ∈ S.powerset, bernoulliWeight S p a *
        (if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := S.powerset) (t := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      have hSub : {r, s} ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hs)⟩
      have hWeight := MasterThinning.sum_containing_eq_prod S {r, s} p hSub
      rw [Finset.prod_insert (Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hs).symm),
        Finset.prod_singleton] at hWeight
      simpa only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero] using
        congrArg (fun w : ℝ => w * Real.log (Nat.gcd (r - 1) (s - 1) : ℕ)) hWeight

/-- Removing outcomes above the pair-product threshold costs at most
the unconditional logarithmic moment divided by the log threshold. -/
theorem restrict (S : Finset ℕ) (p : ℕ → ℝ) (base : Finset ℕ → Prop)
    (hS : ∀ r ∈ S, 1 < r) (hp : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1) (V : ℕ) (hV : 1 < V) :
    chance S p base - cost S p / Real.log V ≤
      chance S p (fun a => base a ∧ PairTorsion.pairs a ≤ V) := by
  have hV' : (1 : ℝ) < V := by exact_mod_cast hV
  have hPos (a : Finset ℕ) (ha : a ∈ S.powerset) : 0 < PairTorsion.pairs a :=
    pairs_pos a (fun r hr => hS r (Finset.mem_powerset.mp ha hr))
  rw [← expected S p hS]
  refine HitRisk.restrict hp base _ _ ?_ (Real.log_pos hV') ?_
  · intro a ha
    exact Real.log_nonneg (by exact_mod_cast hPos a ha)
  · intro a ha h
    have hPa : (0 : ℝ) < PairTorsion.pairs a := by exact_mod_cast hPos a ha
    have hh := (Real.log_le_log_iff hPa (zero_lt_one.trans hV')).mp h.le
    exact_mod_cast hh

end BPSW.PairMoment

#check @BPSW.PairMoment.expected
#check @BPSW.PairMoment.restrict
#print axioms BPSW.PairMoment.expected
#print axioms BPSW.PairMoment.restrict
