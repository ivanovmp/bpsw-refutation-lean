import BPSW.LocalJoin

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.LocalCompression

open LocalJoin
variable {α ι : Type*} {U : ι → Type*} [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]

private theorem double_of_dvd_lt {a b : ℕ} (h : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨k, rfl⟩ := h
  have hk : 1 < k := by
    by_contra! hle
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left a hle)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hk

/-- Keep a generator only if some local exponent would grow. -/
theorem compress (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    ∃ T ⊆ S, 2 ^ T.card ≤ capacity I S u ∧
      ∀ i ∈ I, (T.lcm fun j => orderOf (u i j)) = S.lcm fun j => orderOf (u i j) := by
  let c (i : ι) (T : Finset α) := T.lcm fun j => orderOf (u i j)
  have hc (i : ι) (T : Finset α) : 0 < c i T := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun _ _ => (orderOf_pos _).ne')
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simp [capacity], fun _ _ => rfl⟩
  | @insert j S hj ih =>
    obtain ⟨T, ht, hpow, he⟩ := ih
    have hd (i : ι) : c i S ∣ c i (insert j S) := by
      exact Finset.lcm_dvd fun _ hm => Finset.dvd_lcm (Finset.mem_insert_of_mem hm)
    have hdiv : capacity I S u ∣ capacity I (insert j S) u := by
      unfold capacity
      apply Finset.prod_dvd_prod_of_dvd
      exact fun i _ => hd i
    by_cases h : ∀ i ∈ I, c i S = c i (insert j S)
    · have hcap : capacity I S u = capacity I (insert j S) u :=
        Finset.prod_congr rfl h
      exact ⟨T, ht.trans (Finset.subset_insert _ _), hpow.trans_eq hcap,
        fun i hi => (he i hi).trans (h i hi)⟩
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      have hle (l : ι) : c l S ≤ c l (insert j S) := Nat.le_of_dvd (hc _ _) (hd l)
      have hlt : capacity I S u < capacity I (insert j S) u :=
        Finset.prod_lt_prod (fun l _ => hc l S) (fun l _ => hle l)
          ⟨i, hi, lt_of_le_of_ne (hle i) hne⟩
      refine ⟨insert j T, Finset.insert_subset_insert j ht, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun hjT => hj (ht hjT)), pow_succ']
        exact (Nat.mul_le_mul_left 2 hpow).trans (double_of_dvd_lt hdiv hlt)
      · intro l hl
        rw [Finset.lcm_insert, Finset.lcm_insert, he l hl]

/-- A short subproduct captures the full capacity up to a square. -/
theorem short_product (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    ∃ J ⊆ S, 2 ^ J.card ≤ capacity I S u ∧ capacity I S u ≤ weight I J u ^ 2 := by
  obtain ⟨T, ht, hpow, he⟩ := compress I S u
  obtain ⟨J, hj, hbig⟩ := exists_large I T u
  have heq : capacity I T u = capacity I S u := Finset.prod_congr rfl he
  rw [heq] at hbig
  exact ⟨J, hj.trans ht, (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Finset.card_le_card hj)).trans hpow, hbig⟩

omit [∀ i, Finite (U i)] in
theorem capacity_dvd_card (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    capacity I S u ∣ ∏ i ∈ I, Nat.card (U i) := by
  unfold capacity
  apply Finset.prod_dvd_prod_of_dvd
  exact fun _ _ => Finset.lcm_dvd fun _ _ => orderOf_dvd_natCard _

end BPSW.LocalCompression
#check @BPSW.LocalCompression.compress
#print axioms BPSW.LocalCompression.compress
#check @BPSW.LocalCompression.short_product
#print axioms BPSW.LocalCompression.short_product
#check @BPSW.LocalCompression.capacity_dvd_card
#print axioms BPSW.LocalCompression.capacity_dvd_card
