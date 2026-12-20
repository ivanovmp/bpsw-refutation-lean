import BPSW.SlotSquare

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotCount


open BPSW.SlotSquare BPSW.SlotProduct BPSW.MassBox

variable {N w R : ℕ} {c : ℝ}

theorem count (N : ℕ) (hw : 2 ≤ w) :
    (((Finset.Ioc N (2*N)).filter (HasSquare w)).card:ℝ) ≤ 8*(N:ℝ)/w := by
  let T := Finset.Ioc 1 (2*N+1)
  have ht := SieveSquares.bound T w (2*N+1) hw (fun _ hi => Finset.mem_Ioc.mp hi)
  by_cases hn : N = 0
  · simp [hn]
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  refine le_trans ?_ (ht.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg w)))
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hl,p,hp,hu,h⟩ := Finset.mem_filter.mp hi
      obtain ⟨hx,hy⟩ := Finset.mem_Ioc.mp hl
      change i+1 ∈ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,p,hp,hu,?_⟩
      rw [show (i+1)^2 = i*(i+2)+1 by ring,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left h _
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  · push_cast
    linarith

theorem log_ratio (hn : 2 ≤ N) : Real.log (↑(2*N:ℕ):ℝ) ≤ 2*Real.log N := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn : (2:ℝ) ≤ N)]

theorem sum (p n : ℕ) (e : ℝ) (hn : 2 ≤ N) (hw : 2 ≤ w) (hR : 0 < R)
    (hc : 0 ≤ c) {B : ℝ} (hb : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.Ioc N (2*N), |f i| ≤ B) :
    scale N * (∑ i ∈ Finset.Ioc N (2*N), SlotSum.square p R w n e c i * f i) ≤
      16 * cost R n e * (c/w) * B := by
  let A := cost R n e
  have ha : 0 ≤ A := by unfold A cost SlotLevel.cap; positivity
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) (Nat.cast_nonneg _)
  have he : (∑ i ∈ Finset.Ioc N (2*N), SlotSum.square p R w n e c i * f i) ≤
      ∑ i ∈ Finset.Ioc N (2*N), if HasSquare w i then A*c/Real.log N * B else 0 := by
    refine Finset.sum_le_sum fun i hi => le_trans (le_abs_self _) ?_
    have h := (Finset.mem_Ioc.mp hi).1
    have hu := Real.log_le_log (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr h.le)
    have hv := pointwise p w e (by omega : 1 < i) n hR hc
    rw [abs_mul]
    by_cases hq : HasSquare w i
    · rw [fee,if_pos hq] at hv
      rw [if_pos hq]
      exact mul_le_mul (hv.trans (div_le_div_of_nonneg_left (mul_nonneg ha hc) hl hu))
        (hf i hi) (abs_nonneg _) (by positivity)
    · rw [fee,if_neg hq,mul_zero,zero_div] at hv
      rw [if_neg hq,le_antisymm hv (abs_nonneg _),zero_mul]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (count N hw) (by positivity))) hs).trans ?_
  rw [scale]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (log_ratio hn) (Nat.cast_nonneg N)) (by positivity)).trans_eq ?_
  change _ = 16 * A * (c/w) * B
  field_simp
  ring

end BPSW.SlotCount

#check @BPSW.SlotCount.count
#check @BPSW.SlotCount.log_ratio
#check @BPSW.SlotCount.sum
#print axioms BPSW.SlotCount.count
#print axioms BPSW.SlotCount.log_ratio
#print axioms BPSW.SlotCount.sum
