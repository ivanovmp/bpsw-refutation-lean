import BPSW.FreezeFixed

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotRows BPSW.MassConvolution

namespace BPSW.FreezeSupport

private theorem factor_zero {w q a : ℕ} (hq : q.Prime) (hw : q ≤ w) (hd : q ∣ a) :
    P w a = 0 := by
  unfold P
  split
  · next ha =>
      have he := (Nat.dvd_prime_two_le ha.1 hq.two_le).mp hd
      exact False.elim ((not_le_of_gt ha.2) (he ▸ hw))
  · rfl

private theorem product_zero {w q : ℕ} (hq : q.Prime) (hw : q ≤ w) (l : List ℕ)
    (hd : q ∣ l.prod) : (l.map (P w)).prod = 0 := by
  induction l with
  | nil =>
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | hl
    · simp only [List.map_cons, List.prod_cons, factor_zero hq hw ha, zero_mul]
    · simp only [List.map_cons, List.prod_cons, ih hl, mul_zero]

theorem row {v w j : ℕ} {l : List ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (hl : l ∈ rows v j) :
    (l.map (P w)).prod = 0 := by
  obtain ⟨q, hq, hqv⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hqI, hprime⟩ := Finset.mem_filter.mp hq
  have hwq := (Finset.mem_Icc.mp hqI).2
  have hp := ((SlotRows.mem hv).mp hl).2
  exact product_zero hprime hwq l (hp.symm ▸ Nat.dvd_of_mem_primeFactors hqv)

theorem weight {v w : ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (h : ℝ) (n : ℕ) :
    FreezeHarmonic.weight h w n v = 0 := by
  unfold FreezeHarmonic.weight
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero (fun l hl => row hv hd hl), zero_div]

theorem beta {v w : ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (N p R n : ℕ) (e : ℝ) :
    FreezeFixed.beta N p R w n e v = 0 := by
  rw [FreezeFixed.beta, ShiftTriangle.B]
  apply mul_eq_zero.mpr
  right
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero (fun l hl => by rw [row hv hd hl, zero_mul]), mul_zero]

end BPSW.FreezeSupport

#check @BPSW.FreezeSupport.row
#check @BPSW.FreezeSupport.weight
#check @BPSW.FreezeSupport.beta
#print axioms BPSW.FreezeSupport.row
#print axioms BPSW.FreezeSupport.weight
#print axioms BPSW.FreezeSupport.beta
