import BPSW.MarkInterval
import BPSW.MarginBeta

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkRow


open BPSW.SlotPrice BPSW.ShiftTriangle BPSW.MarkLoss BPSW.MarkInterval BPSW.PrimeMask
open BPSW.FreezeBound BPSW.FreezeFixed BPSW.SlotReplace

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z N L v p R n : ℕ} {e A η : ℝ}
variable {D G : Weight}

theorem bound (hN : 2 ≤ N) (hR : 0 < R) (hw : 1 < w) (hz : w ≤ z)
    (hl : z ≤ L) (hl' : w^2 ≤ L) (hs : S ⊆ mask 1 w)
    (hp : ∀ q ∈ S, 5 ≤ q) (hi : ∀ i ∈ I, P i ⊆ S)
    (hf : fee (H N) w z L I P S ≤ η) (he : 0 ≤ η)
    (ha : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ u, |D u| ≤ |delta w (C w) u|) (hL : ∀ u, 1 ≤ u → u ≤ L → D u = 0)
    (hv : v ∈ Finset.Icc 1 (2*N)) :
    (∑ u ∈ Finset.Icc 1 (2*N/v),
      if N < u*v then (|G (u*v)| * (1-Z I P (u*v-1))) * |D u| * |beta N p R w n e v|
      else 0) ≤ A*η*(↑(2*N:ℕ):ℝ)*(major N R w n e v / v) := by
  have hv' := (Finset.mem_Icc.mp hv).1
  have hm := MarginBeta.point hN hR hv p w n e
  have hm' := (abs_nonneg _).trans hm
  have ht : ∀ i ∈ I, Primes (P i) := fun i h q h' => (PrimeMask.mem.mp (hs (hi i h h'))).1
  by_cases hvp : ∀ q ∈ S, ¬q ∣ v
  swap
  · push Not at hvp
    obtain ⟨q,hq,hqv⟩ := hvp
    obtain ⟨hq',hqw,_⟩ := PrimeMask.mem.mp (hs hq)
    have hx : ¬ Disjoint (MassRough.small w) v.primeFactors :=
      Finset.not_disjoint_iff.mpr ⟨q,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq'.pos,hqw⟩,hq'⟩,Nat.mem_primeFactors.mpr ⟨hq',hqv,by omega⟩⟩
    simp only [FreezeSupport.beta hv' hx,abs_zero,mul_zero,ite_self,Finset.sum_const_zero]
    positivity
  let B := 2*N/v
  by_cases hb : L ≤ B
  swap
  · rw [Finset.sum_eq_zero (fun u hu => by
      obtain ⟨hu',hu''⟩ := Finset.mem_Icc.mp hu
      simp [hL u hu' (hu''.trans (le_of_not_ge hb))])]
    positivity
  have hb' : B ≤ 2*N := Nat.div_le_self _ _
  have hb0 : 0 < B := by omega
  have hh : Real.log B ≤ H N := Real.log_le_log (by positivity) (Nat.cast_le.mpr hb')
  have hq : (B:ℝ) ≤ (↑(2*N:ℕ):ℝ)/v :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (2*N) v)
  have hc := (MarkInterval.bound hw hz hl hl' hb hh hs hp hi hvp hv').trans
    (mul_le_mul hf hq (by positivity) he)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc
    (show 0 ≤ A * major N R w n e v by positivity)).trans_eq (by ring))
  rw [Finset.mul_sum]
  have hsub : Finset.Ioc z B ⊆ Finset.Icc 1 B := by
    intro u hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1,
      (Finset.mem_Ioc.mp hu).2⟩
  refine le_trans (le_of_eq (Finset.sum_subset hsub ?_).symm) (Finset.sum_le_sum ?_)
  · intro u hu h
    obtain ⟨hu',hu''⟩ := Finset.mem_Icc.mp hu
    have huL : u ≤ L := (le_of_not_gt fun h' => h (Finset.mem_Ioc.mpr ⟨h',hu''⟩) : u ≤ z).trans hl
    simp [hL u hu' huL]
  intro u hu
  have h0 := sub_nonneg.mpr (factor (z := u*v-1) ht).2
  split
  · next hx =>
    have hG := hg _ (Finset.mem_Ioc.mpr ⟨hx,(Nat.le_div_iff_mul_le hv').mp (Finset.mem_Ioc.mp hu).2⟩)
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hG h0) (hd u)
      (abs_nonneg _) (by positivity)) hm (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · positivity

end BPSW.MarkRow

#check @BPSW.MarkRow.bound
#print axioms BPSW.MarkRow.bound
