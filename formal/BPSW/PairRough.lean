import BPSW.MarginBeta
import BPSW.SlotPrice

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.PairRough

private theorem coprime_of_rough {u w d : ℕ} (hu : 0 < u)
    (hrough : Disjoint (MassRough.small w) u.primeFactors)
    (hd : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ w) :
    u.Coprime d := by
  apply Nat.coprime_of_dvd
  intro q hq hqu hqd
  exact Finset.disjoint_left.mp hrough
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hd q hq hqd⟩, hq⟩)
    (Nat.mem_primeFactors.mpr ⟨hq, hqu, hu.ne'⟩)

theorem delta_coprime {u w d : ℕ} {c : ℝ} (hu : 0 < u)
    (hD : ShiftTriangle.delta w c u ≠ 0)
    (hd : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ w) :
    u.Coprime d := by
  apply coprime_of_rough hu _ hd
  by_contra hn
  apply hD
  have hP : MassConvolution.P w u = 0 := by
    unfold MassConvolution.P
    apply if_neg
    rintro ⟨hp, hw⟩
    apply hn
    rw [hp.primeFactors]
    apply Finset.disjoint_left.mpr
    intro q hq he
    obtain rfl := Finset.mem_singleton.mp he
    exact (not_le_of_gt hw) (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  rw [ShiftTriangle.delta, Pi.sub_apply, hP, MassConvolution.U, if_neg hn, sub_zero]

theorem beta_coprime {N p R w n v d : ℕ} {e : ℝ} (hv : 0 < v)
    (hB : FreezeFixed.beta N p R w n e v ≠ 0)
    (hd : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ w) :
    v.Coprime d := by
  apply coprime_of_rough hv _ hd
  by_contra hn
  exact hB (FreezeSupport.beta hv hn N p R n e)

theorem delta_bound {N w u b : ℕ} (hu : u ∈ Finset.Icc 1 (2*N))
    (hC : FreezeBound.H N + SlotPrice.C w ≤ 197 * (b : ℝ)) (hb : 197 ≤ b) :
    |ShiftTriangle.delta w (SlotPrice.C w) u| ≤ (b : ℝ)^2 := by
  obtain ⟨hu1, hNu⟩ := Finset.mem_Icc.mp hu
  have hCu : 0 ≤ SlotPrice.C w := by
    unfold SlotPrice.C MassClass.V ShortPair.model
    exact div_nonneg zero_le_one (Finset.prod_nonneg fun q hq =>
      sub_nonneg.mpr ((PrimeMask.limits hq).2.1.trans (by norm_num)))
  have hlog : Real.log (u : ℝ) ≤ FreezeBound.H N :=
    Real.log_le_log (by exact_mod_cast (show 0 < u from hu1)) (Nat.cast_le.mpr hNu)
  have hH : 0 ≤ FreezeBound.H N :=
    (Real.log_nonneg (by exact_mod_cast hu1)).trans hlog
  have hP : |MassConvolution.P w u| ≤ FreezeBound.H N := by
    rw [abs_of_nonneg (SlotDivisors.nonneg _ _), MassConvolution.P]
    split
    · exact hlog
    · exact hH
  have hU : |MassConvolution.U w u (SlotPrice.C w)| ≤ SlotPrice.C w := by
    unfold MassConvolution.U
    split
    · exact (abs_of_nonneg hCu).le
    · simpa only [abs_zero] using hCu
  calc
    _ ≤ FreezeBound.H N + SlotPrice.C w := by
      rw [ShiftTriangle.delta, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add hP hU)
    _ ≤ 197 * (b : ℝ) := hC
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)

theorem beta_bound {N p R w n v b : ℕ} {e : ℝ} (hN : 2 ≤ N) (hR : 0 < R)
    (hv : v ∈ Finset.Icc 1 (2*N)) (hn : (n : ℝ) * FreezeSum.C n R e ≤ (b : ℝ)^2) :
    |FreezeFixed.beta N p R w n e v| ≤ (b : ℝ)^2 :=
  (MarginBeta.bounded hN hR hv p w n e).trans hn

end BPSW.PairRough

#check @BPSW.PairRough.delta_coprime
#check @BPSW.PairRough.beta_coprime
#check @BPSW.PairRough.delta_bound
#check @BPSW.PairRough.beta_bound
#print axioms BPSW.PairRough.delta_coprime
#print axioms BPSW.PairRough.beta_coprime
#print axioms BPSW.PairRough.delta_bound
#print axioms BPSW.PairRough.beta_bound
