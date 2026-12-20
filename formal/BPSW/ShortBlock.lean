import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.ShortBlock

/-- Subsets whose cardinality is within the truncation degree. -/
def terms (S : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter fun W => W.card ≤ r

/-- The alternating inclusion-exclusion polynomial truncated at degree r. -/
noncomputable def poly (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ W ∈ terms S r, ∏ i ∈ W, -g i

/-- The next unsigned elementary symmetric term. -/
noncomputable def extra (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ W ∈ S.powersetCard (r + 1), ∏ i ∈ W, g i

private theorem poly_zero (S : Finset ℕ) (g : ℕ → ℝ) : poly S g 0 = 1 := by
  have he : terms S 0 = {∅} := by
    ext W
    simp [terms]
    rintro rfl
    exact Finset.empty_subset _
  simp [poly, he]

private theorem poly_insert_succ {i : ℕ} {S : Finset ℕ} (hi : i ∉ S)
    (g : ℕ → ℝ) (r : ℕ) :
    poly (insert i S) g (r + 1) = poly S g (r + 1) - g i * poly S g r := by
  unfold poly terms
  simp only [Finset.sum_filter]
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro W hW
  have hn : i ∉ W := Finset.notMem_mono (Finset.mem_powerset.mp hW) hi
  simp only [Finset.card_insert_of_notMem hn, Nat.add_le_add_iff_right,
    Finset.prod_insert hn, mul_ite, mul_zero]

private theorem compare (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (r : ℕ) :
    (Even r → (∏ i ∈ S, (1 - g i)) ≤ poly S g r) ∧
      (Odd r → poly S g r ≤ (∏ i ∈ S, (1 - g i))) := by
  induction S using Finset.induction_on generalizing r with
  | empty => simp [poly, terms, Finset.filter_singleton]
  | @insert i S hi ih =>
    have hS : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hgi := (hg i (Finset.mem_insert_self i S)).1
    cases r with
    | zero =>
      constructor
      · intro _
        rw [poly_zero]
        exact Finset.prod_le_one (fun p hp => sub_nonneg.mpr (hg p hp).2)
          (fun p hp => sub_le_self _ (hg p hp).1)
      · simp
    | succ r =>
      rw [poly_insert_succ hi, Finset.prod_insert hi]
      constructor
      · intro hEven
        have hOdd := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEven)
        calc
          _ = (∏ p ∈ S, (1 - g p)) - g i * (∏ p ∈ S, (1 - g p)) := by ring
          _ ≤ _ := sub_le_sub ((ih hS (r + 1)).1 hEven)
            (mul_le_mul_of_nonneg_left ((ih hS r).2 hOdd) hgi)
      · intro hOdd
        have hEven := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOdd)
        calc
          _ ≤ (∏ p ∈ S, (1 - g p)) - g i * (∏ p ∈ S, (1 - g p)) :=
            sub_le_sub ((ih hS (r + 1)).2 hOdd)
              (mul_le_mul_of_nonneg_left ((ih hS r).1 hEven) hgi)
          _ = _ := by ring

/-- The term added after an even truncation carries a negative sign. -/
theorem poly_succ (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) (hr : Even r) :
    poly S g (r + 1) = poly S g r - extra S g r := by
  have hUnion : terms S (r + 1) = terms S r ∪ S.powersetCard (r + 1) := by
    ext W
    simp only [terms, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
    by_cases h : W ⊆ S
    · simp only [h, true_and]
      omega
    · simp [h]
  have hDis : Disjoint (terms S r) (S.powersetCard (r + 1)) := by
    apply Finset.disjoint_left.mpr
    intro W hW hW'
    have hle := (Finset.mem_filter.mp hW).2
    have he := (Finset.mem_powersetCard.mp hW').2
    omega
  have hSign : Odd (r + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  have he : (∑ W ∈ S.powersetCard (r + 1), ∏ i ∈ W, -g i) = -(extra S g r) := by
    rw [extra, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro W hW
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hW).2, hSign.neg_one_pow, neg_one_mul]
  calc
    _ = poly S g r + (∑ W ∈ S.powersetCard (r + 1), ∏ i ∈ W, -g i) := by
      unfold poly
      rw [hUnion, Finset.sum_union hDis]
    _ = _ := by rw [he, sub_eq_add_neg]

/-- At an even truncation the polynomial upper bounds the avoidance
product, with error at most the next elementary symmetric term. -/
theorem bounds (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hr : Even r) :
    (∏ i ∈ S, (1 - g i)) ≤ poly S g r ∧
      poly S g r ≤ (∏ i ∈ S, (1 - g i)) + extra S g r := by
  refine ⟨(compare S g hg r).1 hr, ?_⟩
  have hOdd := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  have h := (compare S g hg (r + 1)).2 hOdd
  rw [poly_succ S g r hr] at h
  exact sub_le_iff_le_add.mp h

end BPSW.ShortBlock

#check @BPSW.ShortBlock.poly_succ
#check @BPSW.ShortBlock.bounds
#print axioms BPSW.ShortBlock.poly_succ
#print axioms BPSW.ShortBlock.bounds
