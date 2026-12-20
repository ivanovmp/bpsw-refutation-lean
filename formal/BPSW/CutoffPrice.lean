import BPSW.PoolDyadic

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.CutoffPrice

private theorem half_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ)^k) = 2 * (1 - (1 / 2 : ℝ)^N) := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem prime_sum {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ k ∈ Finset.range N, vonMangoldt (p^(k+1)) / ((p^(k+1)).totient : ℝ)) ≤
      4 * (Real.log p / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < p := by linarith
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hgeo : (∑ k ∈ Finset.range N, 1 / (p : ℝ)^k) ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ)^k := by
        apply Finset.sum_le_sum
        intro k _
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _
      _ ≤ 2 := by
        rw [half_sum]
        have : 0 ≤ (1 / 2 : ℝ)^N := by positivity
        linarith
  calc
    _ = (Real.log p / ((p : ℝ) - 1)) * ∑ k ∈ Finset.range N, 1 / (p : ℝ)^k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime hp,
        Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
        Nat.cast_one, div_mul_div_comm, mul_one, mul_comm ((p : ℝ) - 1)]
    _ ≤ (Real.log p / ((p : ℝ) - 1)) * 2 :=
      mul_le_mul_of_nonneg_left hgeo (div_nonneg hlog hsub.le)
    _ ≤ 4 * (Real.log p / (p : ℝ)) := by
      have hinv : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
        apply (div_le_div_iff₀ hsub hpos).2
        linarith
      have hmul := mul_le_mul_of_nonneg_left (a := 2 * Real.log (p : ℝ)) hinv
        (mul_nonneg (by norm_num) hlog)
      calc
        _ = (2 * Real.log (p : ℝ)) * (1 / ((p : ℝ) - 1)) := by ring
        _ ≤ (2 * Real.log (p : ℝ)) * (2 / (p : ℝ)) := hmul
        _ = _ := by ring

/-- An upper bound for the von Mangoldt price of divisors of a smooth modulus. -/
theorem bound {Q n : ℕ} (hQ : 0 < Q) (h : ∀ p ∈ Q.primeFactors, p ≤ 2^n) :
    (∑ m ∈ Q.divisors, vonMangoldt m / (Nat.totient m : ℝ)) ≤ 48 * (n : ℝ) := by
  let value := fun m : ℕ => vonMangoldt m / (m.totient : ℝ)
  let pairs := Q.primeFactors ×ˢ Finset.range Q
  let power := fun t : ℕ × ℕ => t.1 ^ (t.2+1)
  have hNonneg (m : ℕ) : 0 ≤ value m :=
    div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hSub : Q.divisors.filter IsPrimePow ⊆ pairs.image power := by
    intro m hm
    obtain ⟨hm, hmPow⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff m).mp hmPow
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hdiv := (Nat.mem_divisors.mp hm).1
    have hk : k < Q :=
      (Nat.lt_succ_self k).trans_le <|
        (Nat.le_of_lt (Nat.lt_pow_self (n := k+1) hp.one_lt)).trans (Nat.le_of_dvd hQ hdiv)
    apply Finset.mem_image.mpr
    refine ⟨⟨p, k⟩, Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hk⟩, rfl⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hdiv, hQ.ne'⟩
  have hInj : Set.InjOn power (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨p, k⟩ ht ⟨r, l⟩ hu heq
    have hp := (Nat.mem_primeFactors.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht)).1).1
    have hr := (Nat.mem_primeFactors.mp (Finset.mem_product.mp (Finset.mem_coe.mp hu)).1).1
    obtain ⟨ha, he⟩ := hp.pow_inj' hr (Nat.succ_ne_zero k) (Nat.succ_ne_zero l) heq
    exact Prod.ext ha (Nat.succ.inj he)
  change (∑ m ∈ Q.divisors, value m) ≤ _
  calc
    _ = ∑ m ∈ Q.divisors.filter IsPrimePow, value m := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : IsPrimePow m
      · rw [if_pos hm]
      · rw [if_neg hm]
        exact div_eq_zero_iff.mpr (Or.inl (vonMangoldt_eq_zero_iff.mpr hm))
    _ ≤ ∑ m ∈ pairs.image power, value m :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun m _ _ => hNonneg m)
    _ = ∑ p ∈ Q.primeFactors, ∑ k ∈ Finset.range Q, value (p^(k+1)) := by
      rw [Finset.sum_image hInj, Finset.sum_product]
    _ ≤ ∑ p ∈ Q.primeFactors, 4 * (vonMangoldt p / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Nat.mem_primeFactors.mp hp).1
      rw [vonMangoldt_apply_prime hp']
      exact prime_sum hp' Q
    _ ≤ 4 * ∑ m ∈ Finset.Icc 1 (2^n), vonMangoldt m / (m : ℝ) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.one_le, h p hp⟩
      · intro m _ _
        exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ 48 * (n : ℝ) := by
      have hdyadic := PoolDyadic.first n
      linarith

end BPSW.CutoffPrice

#check @BPSW.CutoffPrice.bound
#print axioms BPSW.CutoffPrice.bound
