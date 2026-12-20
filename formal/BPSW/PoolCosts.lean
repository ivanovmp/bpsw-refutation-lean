import BPSW.PairMoment

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical

namespace BPSW.PoolCosts

noncomputable def kernel (r s : ℕ) := Real.log (Nat.gcd (r-1) (s-1) : ℕ)

noncomputable def total (S : Finset ℕ) (p q : ℕ → ℝ) :=
  ∑ r ∈ S, ∑ s ∈ S, p r * q s * kernel r s

variable {S : Finset ℕ} {p q : ℕ → ℝ} {a D h C : ℝ} {X : ℕ}

theorem over (hp : ∀ r ∈ S, 0 ≤ p r) : PairMoment.cost S p ≤ total S p p := by
  refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun s hs _ => ?_
  have hl : 0 ≤ kernel r s := by
    unfold kernel
    rcases Nat.eq_zero_or_pos (Nat.gcd (r-1) (s-1)) with hh|hh
    · simp [hh]
    exact Real.log_nonneg (by exact_mod_cast hh)
  exact mul_nonneg (mul_nonneg (hp r hr) (hp s hs)) hl

theorem upper (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hh : 1+Real.log X ≤ h)
    (hp : ∀ r ∈ S, 0 ≤ p r) (hq : ∀ r ∈ S, 0 ≤ q r) :
    total S p q ≤ (∑ r ∈ S, p r)*(∑ s ∈ S, q s)*h := by
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun s h' => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hp _ hr) (hq _ h'))
  have h1 := Nat.sub_pos_of_lt (hs r hr).1
  have h2 := Nat.gcd_pos_of_pos_left (s-1) h1
  have h3 := (Nat.gcd_le_left (s-1) h1).trans ((Nat.sub_le _ _).trans (hs r hr).2)
  exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr h3)).trans (by linarith)

theorem bound (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hh : 1+Real.log X ≤ h)
    (hh' : 1 ≤ h) (hp : ∀ r ∈ S, 0 ≤ p r) (hq : ∀ r ∈ S, 0 ≤ q r)
    (ha : 0 ≤ a) (hd : 0 ≤ D)
    (hl : (∑ r ∈ S, p r) ≤ a*D) (hr : (∑ r ∈ S, q r) ≤ a/h)
    (hc : total S p p ≤ C*a^2) :
    PairMoment.cost S (fun r => p r + q r) ≤ (C+2*D+1)*a^2 := by
  have h0 := Finset.sum_nonneg hp
  have h1 := Finset.sum_nonneg hq
  have ht : 0 < h := by linarith
  have hm := (upper hs hh hp hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hr h1 (by positivity)) ht.le)
  have hn := (upper hs hh hq hp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hr hl h0 (by positivity)) ht.le)
  have ho := (upper hs hh hq hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hr.trans (div_le_self ha hh')) hr h1 ha) ht.le)
  have he : total S (fun r => p r + q r) (fun r => p r + q r) =
      total S p p + total S p q + (total S q p + total S q q) := by
    unfold total
    simp only [add_mul,mul_add,Finset.sum_add_distrib]
    ac_rfl
  refine (over (fun r hr => add_nonneg (hp r hr) (hq r hr))).trans ?_
  rw [he]
  refine (add_le_add (add_le_add hc hm) (add_le_add hn ho)).trans_eq ?_
  field_simp
  ring

end BPSW.PoolCosts

#check @BPSW.PoolCosts.over
#check @BPSW.PoolCosts.upper
#check @BPSW.PoolCosts.bound
#print axioms BPSW.PoolCosts.over
#print axioms BPSW.PoolCosts.upper
#print axioms BPSW.PoolCosts.bound
