import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open Filter

namespace BPSW.MassDyad

private def interval (n : ℕ) : Finset ℕ := (Finset.Ioc n (2*n)).filter Nat.Prime

private theorem central_bound {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^(interval n).card := by
  let S := (Finset.range (2*n/3+1)).filter Nat.Prime
  let T := interval n
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hn₀ : 0 < 2*n := by omega
  have hS : S ⊆ Finset.range (2*n+1) := by
    intro p hp
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  have hT : T ⊆ Finset.range (2*n+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
  have hdis : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpt
    have hs := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have ht := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpt).1).1
    omega
  have hsplit : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ T, f p := by
    rw [← Finset.prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset (Finset.union_subset hS hT)
    intro q hq hnot
    by_cases hqp : q.Prime
    · have hqsmall : q ≤ n := by
        by_contra! h
        exact hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hq)⟩, hqp⟩)))
      have hqlarge : 2*n < 3*q := by
        by_contra! h
        have hle : q ≤ 2*n/3 := by omega
        exact hnot (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hqp⟩)))
      simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hqsmall hqlarge,
        pow_zero]
    · simp [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom hqp]
  have hsmall : (∏ p ∈ S, f p) ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' (fun p _ => show f p ≤ 2*n from
        Nat.pow_factorization_choose_le hn₀)).trans ?_
      have hsub : S.filter (fun p => p ≤ Nat.sqrt (2*n)) ⊆ Finset.Icc 1 (Nat.sqrt (2*n)) := by
        intro p hp
        obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2.one_le, hle⟩
      have hc : (S.filter fun p => p ≤ Nat.sqrt (2*n)).card ≤ Nat.sqrt (2*n) :=
        (Finset.card_le_card hsub).trans_eq (by simp)
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right hn₀ hc
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' (g := fun p : ℕ => p) (fun p hp => ?_)).trans ?_
      · obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hp
        have hp' := (Finset.mem_filter.mp hs).2
        have he := Nat.factorization_choose_le_one (k := n) (Nat.sqrt_lt'.mp (not_le.mp hgt))
        exact (Nat.pow_le_pow_right hp'.pos he).trans_eq (pow_one _)
      · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have hlarge : (∏ p ∈ T, f p) ≤ (2*n)^T.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hpI, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
    have he : 2*n < p^2 := by
      rw [pow_two]
      have hh := Nat.mul_le_mul (show 2 ≤ p by omega) (show n+1 ≤ p by omega)
      omega
    exact ((Nat.pow_le_pow_right hp'.pos (Nat.factorization_choose_le_one he)).trans_eq
      (pow_one _)).trans hhi
  rw [hsplit]
  exact Nat.mul_le_mul hsmall hlarge

private theorem log_error {n : ℕ} (hn : (200 : ℕ)^4 ≤ n) :
    Real.log (n : ℝ) + (Nat.sqrt (2*n) : ℝ)*Real.log (↑(2*n : ℕ) : ℝ) ≤ (n : ℝ)/12 := by
  let q : ℝ := ↑(2*n : ℕ)
  let z := Real.sqrt (Real.sqrt q)
  have hq : q = 2*(n : ℝ) := by dsimp [q]; push_cast; rfl
  have hn₁ : (200 : ℝ)^4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq₁ : (200 : ℝ)^4 ≤ q := by rw [hq]; linarith
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hz₂ : z^2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz₄ : z^4 = q := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz₂, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hz : (200 : ℝ) ≤ z :=
    (pow_le_pow_iff_left₀ (by norm_num) hz₀ (by decide : (4 : ℕ) ≠ 0)).mp (hq₁.trans_eq hz₄.symm)
  have hlogq : Real.log q ≤ 4*z := by
    rw [← hz₄, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < z by linarith)]
  have hlogn : Real.log (n : ℝ) ≤ 4*z :=
    (Real.log_le_log (by linarith : 0 < (n : ℝ)) (by rw [hq]; linarith)).trans hlogq
  have hsqrt : (Nat.sqrt (2*n) : ℝ) ≤ z^2 := by
    rw [hz₂]
    exact Real.nat_sqrt_le_real_sqrt
  have hqlog₀ : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hz₃ : z ≤ z^3 := le_self_pow₀ (by linarith) (by decide)
  have hlarge : 8*z^3 ≤ (n : ℝ)/12 := by
    have h := mul_le_mul_of_nonneg_right hz (pow_nonneg hz₀ 3)
    rw [← pow_succ', hz₄, hq] at h
    linarith only [h, pow_nonneg hz₀ 3]
  change Real.log (n : ℝ) + (Nat.sqrt (2*n) : ℝ)*Real.log q ≤ _
  calc
    _ ≤ 4*z+z^2*(4*z) := add_le_add hlogn (mul_le_mul hsqrt hlogq hqlog₀ (sq_nonneg _))
    _ = 4*z+4*z^3 := by ring
    _ ≤ 8*z^3 := by linarith only [hz₃]
    _ ≤ _ := hlarge

/-- A quantitative lower bound for the number of primes in a dyadic interval. -/
theorem lower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ)/4 ≤ Real.log (↑(2*n : ℕ) : ℝ)*(((Finset.Ioc n (2*n)).filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_ge_atTop ((200 : ℕ)^4)] with n hn
  have hn' : 2 < n := (by norm_num : 2 < (200 : ℕ)^4).trans_le hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc₀ : (0 : ℝ) < n.centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have hq₀ : (0 : ℝ) < (↑(2*n : ℕ) : ℝ) := by positivity
  have hlo : (4 : ℝ)^n ≤ (n : ℝ)*(n.centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n (by omega)).le
  have hloglo := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_mul hn₀.ne' hc₀.ne'] at hloglo
  have hup : (n.centralBinom : ℝ) ≤ (↑(2*n : ℕ) : ℝ)^Nat.sqrt (2*n) *
      (4 : ℝ)^(2*n/3 : ℕ) * (↑(2*n : ℕ) : ℝ)^(interval n).card := by
    exact_mod_cast central_bound hn'
  have hlogup := Real.log_le_log hc₀ hup
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    at hlogup
  simp only [Real.log_pow] at hlogup
  have h4 : 1 ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num at h ⊢
    linarith
  have hdiv : (↑(2*n/3 : ℕ) : ℝ) ≤ 2*(n : ℝ)/3 := by
    calc
      _ ≤ (↑(2*n : ℕ) : ℝ)/3 := Nat.cast_div_le
      _ = _ := by push_cast; rfl
  have hc := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ Real.log 4 by linarith)
  have hmargin := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (n : ℝ)/3 by positivity)
  have he := log_error hn
  change _ ≤ Real.log (↑(2*n : ℕ) : ℝ)*((interval n).card : ℝ)
  linarith only [hloglo, hlogup, hc, hmargin, he]

end BPSW.MassDyad

#check @BPSW.MassDyad.lower
#print axioms BPSW.MassDyad.lower
