import BPSW.BoxSmall

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands
open BPSW.BoxSplit

namespace BPSW.BoxCharge

variable {Q R : ℕ} {a b : ℝ} {g : Packet → ℝ}

theorem count (Q R : ℕ) :
    ((allPackets Q).filter fun i => i.1 ≤ R^2).card ≤ R^4 := by
  refine le_trans (Finset.card_le_card ?_) ((SieveSmall.count (R^2) Q
    (fun _ => False)).trans_eq (by ring))
  intro i hi
  obtain ⟨hi,hR⟩ := Finset.mem_filter.mp hi
  obtain ⟨⟨hl,_⟩,hh⟩ := SieveBands.mem.mp hi
  exact SieveBands.mem.mpr ⟨⟨hl,hR⟩,hh⟩

theorem point (hR : 0 < R) (ha : 0 ≤ a) (i : Packet) (hi : i ∈ allPackets Q)
    (hg : 0 ≤ g i) (hs : g i ≤ (i.1:ℝ) * a) :
    C / Real.sqrt i.1 * g i ≤
      (if i.1 ≤ R^2 then C * R * a else 0) + C / (R:ℝ) * g i := by
  have hc : 0 < C := by unfold C; positivity
  have hf : 0 < (i.1:ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one
    (SieveBands.mem.mp hi).1.1)
  have he : 0 < Real.sqrt i.1 := Real.sqrt_pos.mpr hf
  split
  · rename_i h
    have hu : Real.sqrt i.1 ≤ R := (Real.sqrt_le_iff).mpr
      ⟨Nat.cast_nonneg _,by exact_mod_cast h⟩
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) hg)
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    have ht : C / Real.sqrt i.1 * (i.1:ℝ) = C * Real.sqrt i.1 := by
      rw [div_mul_eq_mul_div,div_eq_iff he.ne',mul_assoc,← pow_two,Real.sq_sqrt hf.le]
    rw [← mul_assoc,ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) ha
  rename_i h
  have hl : (R:ℝ) ≤ Real.sqrt i.1 :=
    (Real.le_sqrt (Nat.cast_nonneg _) hf.le).mpr
      (by exact_mod_cast (le_of_not_ge h))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le (by positivity) hl) hg

theorem row (hR : 0 < R) (ha : 0 ≤ a)
    (hg : ∀ i ∈ allPackets Q, 0 ≤ g i) (hs : ∀ i ∈ allPackets Q, g i ≤ (i.1:ℝ) * a)
    (hb : (∑ i ∈ allPackets Q, g i) ≤ b) :
    (∑ i ∈ allPackets Q, C / Real.sqrt i.1 * g i) ≤
      C * R^5 * a + C / (R:ℝ) * b := by
  have hc : 0 < C := by unfold C; positivity
  refine (Finset.sum_le_sum (fun i hi => point hR ha i hi (hg _ hi) (hs _ hi))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  have hh : (((allPackets Q).filter fun i => i.1 ≤ R^2).card:ℝ) ≤ (R:ℝ)^4 := by
    exact_mod_cast count Q R
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ C*R*a)).trans_eq (by ring)

variable {S F : Finset ℕ} {w : ℕ → ℝ} {z : ℕ}

theorem budget_bound (hp : Primes S) (hz : 1 < z) (hu : ∀ p ∈ S, p ≤ z)
    (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ V, Primes V → ∀ i ∈ allPackets Q,
      BoxSplit.norm F w (modulus V) i ≤ (i.1:ℝ) * (2^V.card * a))
    (hl : ∀ V, Primes V → (∑ i ∈ allPackets Q, BoxSplit.norm F w (modulus V) i) ≤ b) :
    budget S Q (error F w Q) ≤ C*R^5*a*(top z)^8 + C/R*b*(top z)^4 := by
  have hc : 0 < C := by unfold C; positivity
  refine (BoxSplit.bound F w Q hp).trans ?_
  refine le_trans (b := ∑ V ∈ S.powerset, (C*R^5*a * fee 8 V + C/R*b * fee 4 V)) ?_ ?_
  · refine Finset.sum_le_sum fun V hV => ?_
    have hv : Primes V := fun p h => hp p (Finset.mem_powerset.mp hV h)
    have hh := row hR (by positivity) (fun i _ => BoxSplit.nonneg F w (modulus V) i)
      (hs V hv) (hl V hv)
    refine (mul_le_mul_of_nonneg_left hh (pos 4 V)).trans_eq ?_
    rw [← shift]
    ring
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (total hp hz hu 8) (by positivity))
    (mul_le_mul_of_nonneg_left (total hp hz hu 4) (by positivity))

end BPSW.BoxCharge

#check @BPSW.BoxCharge.count
#check @BPSW.BoxCharge.point
#check @BPSW.BoxCharge.row
#check @BPSW.BoxCharge.budget_bound
#print axioms BPSW.BoxCharge.count
#print axioms BPSW.BoxCharge.point
#print axioms BPSW.BoxCharge.row
#print axioms BPSW.BoxCharge.budget_bound
