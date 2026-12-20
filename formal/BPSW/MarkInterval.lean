import BPSW.MarkLoss

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkInterval


open BPSW.SlotPrice BPSW.MassClass BPSW.ShiftTriangle BPSW.MarkAvoid
open BPSW.MarkLoss BPSW.MarkModel BPSW.PrimeMask

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z B L v : ℕ} {h : ℝ}

noncomputable def fee (h : ℝ) (w z L : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (S : Finset ℕ) :=
  2 * (h * V z + 1) * (∑ i ∈ I, E (P i)) +
    I.card * (h * (z:ℝ)^880 + C w * (w:ℝ)^880) / L +
    2 * (h+C w) * (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2)

theorem bound (hw : 1 < w) (hz : w ≤ z) (hl : z ≤ L) (hl' : w^2 ≤ L)
    (hb : L ≤ B) (hh : Real.log B ≤ h) (hs : S ⊆ mask 1 w)
    (hp : ∀ p ∈ S, 5 ≤ p) (hi : ∀ i ∈ I, P i ⊆ S)
    (hv : ∀ p ∈ S, ¬p ∣ v) (hv' : 0 < v) :
    (∑ u ∈ Finset.Ioc z B, |delta w (C w) u| * (1-Z I P (u*v-1))) ≤
      fee h w z L I P S * B := by
  have ht : ∀ i ∈ I, Primes (P i) := fun i h p h' => (PrimeMask.mem.mp (hs (hi i h h'))).1
  let D (u : ℕ) := |delta w (C w) u|
  let F (i u : ℕ) := if miss (P i) u v then D u else 0
  let G (p u : ℕ) := if u*v ≡ 1 [MOD p^2] then D u else 0
  have hu (u : ℕ) (hu : u ∈ Finset.Ioc z B) :
      D u * (1-Z I P (u*v-1)) ≤ (∑ i ∈ I, F i u) + (∑ p ∈ S, G p u) := by
    have hu' := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1
    refine (mul_le_mul_of_nonneg_left (loss ht hi (Nat.mul_pos hu' hv')) (abs_nonneg _)).trans_eq ?_
    simp only [mul_add,Finset.mul_sum,mul_ite,mul_one,mul_zero,D,F,G]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s := Finset.Ioc z B)]
  unfold fee
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have hm (i : ℕ) (h' : i ∈ I) := MarkMissing.bound hw hz (hl.trans hb) hh
      ((hi i h').trans hs) (fun p h'' => hp p (hi i h' h'')) (fun p h'' => hv p (hi i h' h''))
    refine (Finset.sum_le_sum hm).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
    have hh' := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))).trans hh
    have hl0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hq := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb : (L:ℝ) ≤ B)
      (by positivity : 0 ≤ I.card * (h * (z:ℝ)^880 + C w * (w:ℝ)^880) / L)
    rw [div_mul_cancel₀ _ hl0.ne'] at hq
    linarith only [hq]
  · have hm (p : ℕ) (h' : p ∈ S) := MarkCostOne.square hw (hl.trans hb) hh
      (PrimeMask.mem.mp (hs h')).1 (hv p h')
      ((Nat.pow_le_pow_left (PrimeMask.mem.mp (hs h')).2.1 2).trans (hl'.trans hb))
    refine (Finset.sum_le_sum hm).trans_eq ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring

end BPSW.MarkInterval

#check @BPSW.MarkInterval.bound
#print axioms BPSW.MarkInterval.bound
