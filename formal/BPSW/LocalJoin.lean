import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.LocalJoin

variable {α G : Type*} [CommGroup G] [Finite G]

private theorem join_pow {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    (Nat.lcm a b)^n = Nat.lcm (a^n) (b^n) := by
  apply Nat.factorization_inj (show (Nat.lcm a b)^n ≠ 0 from
    pow_ne_zero _ (Nat.lcm_ne_zero ha hb)) (show Nat.lcm (a^n) (b^n) ≠ 0 from
    Nat.lcm_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  rw [Nat.factorization_pow, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    Nat.factorization_pow, Nat.factorization_pow]
  ext p
  simp only [Finsupp.sup_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (Nat.mul_max_mul_left _ _ _).symm

private theorem join_dvd (S : Finset α) (f : α → ℕ) (hn : ∀ i, f i ≠ 0)
    (n b : ℕ) (h : ∀ i ∈ S, f i ^ n ∣ b) : (S.lcm f)^n ∣ b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S _ ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm (f j) (S.lcm f))^n ∣ b
    rw [join_pow (hn j) (Finset.lcm_ne_zero_iff.mpr fun i _ => hn i)]
    exact Nat.lcm_dvd (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Finite G] in
private theorem flip_dvd (S : Finset α) (u : α → G) (j : α) (hj : j ∉ S) :
    orderOf (u j) ^ S.powerset.card ∣
      ∏ J ∈ (insert j S).powerset, orderOf (∏ i ∈ J, u i) := by
  rw [Finset.prod_powerset_insert hj, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro J hJ
  have hn : j ∉ J := fun h => hj (Finset.mem_powerset.mp hJ h)
  rw [Finset.prod_insert hn, mul_comm (u j)]
  exact (Commute.orderOf_dvd_lcm_mul (Commute.all _ _)).trans (Nat.lcm_dvd_mul _ _)

/-- Pairing subsets at one generator and then taking the least common
multiple gives an integer form of the local lower bound. -/
theorem coordinate_dvd (S : Finset α) (u : α → G) :
    (S.lcm fun i => orderOf (u i)) ^ S.powerset.card ∣
      (∏ J ∈ S.powerset, orderOf (∏ i ∈ J, u i)) ^ 2 := by
  refine join_dvd S _ (fun i => (orderOf_pos _).ne') _ _ ?_
  intro j hj
  have h := flip_dvd (S.erase j) u j (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hj] at h
  have hn : S.powerset.card = (S.erase j).powerset.card * 2 := by
    rw [Finset.card_powerset, Finset.card_powerset, ← pow_succ,
      Finset.card_erase_add_one hj]
  rw [hn, pow_mul]
  exact pow_dvd_pow_of_dvd h 2

variable {ι : Type*} {U : ι → Type*} [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]

noncomputable def capacity (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) : ℕ :=
  ∏ i ∈ I, S.lcm fun j => orderOf (u i j)

noncomputable def weight (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) : ℕ :=
  ∏ i ∈ I, orderOf (∏ j ∈ S, u i j)

theorem capacity_dvd (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    capacity I S u ^ S.powerset.card ∣ ∏ J ∈ S.powerset, weight I J u ^ 2 := by
  unfold capacity weight
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm (s := S.powerset)]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [Finset.prod_pow]
  exact coordinate_dvd S (u i)

/-- A single binary subproduct realizes at least half the sum of
logarithms of local exponents. -/
theorem exists_large (I : Finset ι) (S : Finset α) (u : ∀ i, α → U i) :
    ∃ J ⊆ S, capacity I S u ≤ weight I J u ^ 2 := by
  by_contra! h
  have hp (J : Finset α) : 0 < weight I J u ^ 2 :=
    pow_pos (Finset.prod_pos fun _ _ => orderOf_pos _) _
  have hle := Nat.le_of_dvd (Finset.prod_pos fun J _ => hp J) (capacity_dvd I S u)
  apply (not_lt_of_ge hle)
  rw [← Finset.prod_const]
  exact Finset.prod_lt_prod_of_nonempty
    (fun J _ => hp J) (fun J hJ => h J (Finset.mem_powerset.mp hJ)) ⟨∅, by simp⟩

end BPSW.LocalJoin

#check @BPSW.LocalJoin.coordinate_dvd
#print axioms BPSW.LocalJoin.coordinate_dvd
#check @BPSW.LocalJoin.capacity_dvd
#print axioms BPSW.LocalJoin.capacity_dvd
#check @BPSW.LocalJoin.exists_large
#print axioms BPSW.LocalJoin.exists_large
