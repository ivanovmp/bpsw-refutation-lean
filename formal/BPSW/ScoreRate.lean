import BPSW.ScoreEstimate

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortPair BPSW.ScoreModel

namespace BPSW.ScoreRate

private theorem scale_empty {q : ℕ} (hp : q.Prime) :
    scale ∅ q = 1 / ((q : ℝ) - 1) := by
  simp [scale, Nat.totient_prime hp, Nat.cast_sub hp.one_le]

private theorem marked_sq {x : ℝ} (hx : 5 ≤ x) :
    (1 - (3/2)/(x-1))^2 ≤ (1 - 1/(x-1))^2 * (1 - 1/x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  calc
    _ = (x * (x-5/2)^2) / ((x-1)^2 * x) := by
      field_simp [hx0.ne', hx1.ne']
      ring
    _ ≤ ((x-2)^2 * (x-1)) / ((x-1)^2 * x) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hd : (x-2)^2 * (x-1) - x * (x-5/2)^2 = (7/4)*x - 4 := by ring
      linarith
    _ = _ := by
      field_simp [hx0.ne', hx1.ne']
      ring

private theorem loss_nonneg {q : ℕ} (hq : 5 ≤ q) :
    0 ≤ 1 - 1 / (q : ℝ) := by
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have h : 1 / (q : ℝ) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact sub_nonneg.mpr (h.trans_eq (by norm_num))

theorem discount_subset {S R R' : Finset ℕ} (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q)
    (hR' : R' ⊆ R ∩ S) :
    model S (scale R) ≤ model S (scale ∅) * Real.sqrt (∏ q ∈ R', (1 - 1/(q : ℝ))) := by
  have hR'S : R' ⊆ S := fun q hq => (Finset.mem_inter.mp (hR' hq)).2
  have hR'R : R' ⊆ R := fun q hq => (Finset.mem_inter.mp (hR' hq)).1
  have hmodel (A : Finset ℕ) : 0 ≤ model S (scale A) :=
    Finset.prod_nonneg fun q hq => sub_nonneg.mpr
      ((point A (hp q hq) (hS q hq)).2.1.trans (by norm_num))
  have hloss : 0 ≤ ∏ q ∈ R', (1 - 1 / (q : ℝ)) :=
    Finset.prod_nonneg fun q hq => loss_nonneg (hS q (hR'S hq))
  have hfilter : S.filter (fun q => q ∈ R') = R' := by
    ext q
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hR'S h, h⟩⟩
  have hprod :
      (model S (scale R))^2 ≤ (model S (scale ∅))^2 * ∏ q ∈ R', (1 - 1/(q : ℝ)) := by
    rw [model, model, ← Finset.prod_pow, ← Finset.prod_pow, ← hfilter,
      Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun q _ => sq_nonneg _)
    intro q hq
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hS q hq
    have hqp := hp q hq
    rw [scale_empty hqp]
    by_cases hqR' : q ∈ R'
    · simpa only [if_pos hqR', scale, if_pos (hR'R hqR'), Nat.totient_prime hqp,
        Nat.cast_sub hqp.one_le, Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
        marked_sq hq'
    · rw [if_neg hqR', mul_one]
      have hscale : 1 / ((q : ℝ) - 1) ≤ scale R q := by
        rw [← scale_empty hqp]
        simp only [scale, Finset.notMem_empty, if_false, add_zero]
        exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (sub_nonneg.mpr
        ((point R hqp (hS q hq)).2.1.trans (by norm_num))) (sub_le_sub_left hscale 1) _
  apply (sq_le_sq₀ (hmodel R) (mul_nonneg (hmodel ∅) (Real.sqrt_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt hloss]

theorem discount {S R : Finset ℕ} (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hR : R ⊆ S) :
    model S (scale R) ≤ model S (scale ∅) * Real.sqrt (∏ q ∈ R, (1 - 1/(q : ℝ))) :=
  discount_subset hp hS (fun _ hq => Finset.mem_inter.mpr ⟨hq, hR hq⟩)

theorem base {S : Finset ℕ} (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) :
    model S (scale ∅) ≤ ∏ q ∈ S, (1 - 1/(q : ℝ)) := by
  unfold model
  apply Finset.prod_le_prod
  · intro q hq
    exact sub_nonneg.mpr ((point ∅ (hp q hq) (hS q hq)).2.1.trans (by norm_num))
  · intro q hq
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hS q hq
    rw [scale_empty (hp q hq)]
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

end BPSW.ScoreRate

#check @BPSW.ScoreRate.discount_subset
#check @BPSW.ScoreRate.discount
#check @BPSW.ScoreRate.base
#print axioms BPSW.ScoreRate.discount_subset
#print axioms BPSW.ScoreRate.discount
#print axioms BPSW.ScoreRate.base
