import BPSW.MassRough

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.MassConvolution

noncomputable def U (w m : ℕ) (c : ℝ) :=
  if Disjoint (MassRough.small w) m.primeFactors then c else 0

noncomputable def P (w p : ℕ) :=
  if p.Prime ∧ w < p then Real.log p else 0

private theorem large_of_rough {w m p : ℕ} (h : Disjoint (MassRough.small w) m.primeFactors)
    (hp : p ∈ m.primeFactors) : w < p := by
  apply lt_of_not_ge
  intro hle
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact Finset.disjoint_left.mp h
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime⟩) hp

private theorem rough_div_iff {w m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hw : w < p)
    (hd : p ∣ m) :
    Disjoint (MassRough.small w) (m/p).primeFactors ↔
      Disjoint (MassRough.small w) m.primeFactors := by
  have hmul := Nat.mul_div_cancel' hd
  have hpos : m/p ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hm.ne' hmul.symm
  have hFactors : m.primeFactors = {p} ∪ (m/p).primeFactors := by
    calc
      _ = (p*(m/p)).primeFactors := congrArg Nat.primeFactors hmul.symm
      _ = _ := by rw [Nat.primeFactors_mul hp.ne_zero hpos, hp.primeFactors]
  have hsmall : Disjoint (MassRough.small w) ({p} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq h
    obtain rfl := Finset.mem_singleton.mp h
    exact (not_le_of_gt hw) (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  rw [hFactors, Finset.disjoint_union_right]
  exact ⟨fun h => ⟨hsmall, h⟩, And.right⟩

theorem convolution {w m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (∑ p ∈ m.divisors, P w p * U w (m/p) c) =
      U w m c * Real.log (∏ p ∈ m.primeFactors, (p : ℝ)) := by
  have hterm (p : ℕ) (hp : p ∈ m.divisors) :
      P w p * U w (m/p) c = if p.Prime then U w m c * Real.log p else 0 := by
    by_cases h : p.Prime
    · by_cases hw : w < p
      · have hU : U w (m/p) c = U w m c := by
          simp only [U, rough_div_iff hm h hw (Nat.mem_divisors.mp hp).1]
        rw [P, if_pos ⟨h, hw⟩, hU, if_pos h, mul_comm]
      · have hd : ¬ Disjoint (MassRough.small w) m.primeFactors := fun hd =>
          hw (large_of_rough hd (Nat.mem_primeFactors.mpr ⟨h, (Nat.mem_divisors.mp hp).1,
            Nat.ne_of_gt hm⟩))
        simp [P, U, h, hw, hd]
    · simp [P, h]
  have hprimes : m.divisors.filter Nat.Prime = m.primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun h => ⟨⟨h.2.1, h.2.2⟩, h.1⟩⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hprimes, ← Finset.mul_sum]
  rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]

theorem bound {w m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    let S := ∑ p ∈ m.divisors, P w p * U w (m/p) c
    0 ≤ U w m c * Real.log m - S ∧
      U w m c * Real.log m - S ≤
        if ∃ p : ℕ, p.Prime ∧ w < p ∧ p^2 ∣ m then U w m c * Real.log m else 0 := by
  dsimp only
  rw [convolution hm c]
  by_cases hr : Disjoint (MassRough.small w) m.primeFactors
  · rw [U, if_pos hr]
    have hOne : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, ← Nat.cast_one, Nat.cast_le]
      exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
    have hLe : (∏ p ∈ m.primeFactors, (p : ℝ)) ≤ (m : ℝ) := by
      rw [← Nat.cast_prod, Nat.cast_le]
      exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have hLog := Real.log_le_log (zero_lt_one.trans_le hOne) hLe
    refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hLog hc), ?_⟩
    split_ifs with h
    · exact sub_le_self _ (mul_nonneg hc (Real.log_nonneg hOne))
    · have hsq : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
        have hdv : p^2 ∣ m := by simpa only [pow_two] using hd
        have hf := Nat.mem_primeFactors.mpr
          ⟨hp, (dvd_mul_right p p).trans hd, Nat.ne_of_gt hm⟩
        h ⟨p, hp, large_of_rough hr hf, hdv⟩
      have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hsq)
      rw [Nat.cast_prod] at he
      simp only [he, sub_self, le_refl]
  · simp [U, hr]

end BPSW.MassConvolution

#check @BPSW.MassConvolution.convolution
#check @BPSW.MassConvolution.bound
#print axioms BPSW.MassConvolution.convolution
#print axioms BPSW.MassConvolution.bound
