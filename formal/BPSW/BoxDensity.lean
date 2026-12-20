import BPSW.BoxDecay

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxDecay

namespace BPSW.BoxDensity

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)
variable {l D Q j n : ℕ} {μ c ε : ℝ}

noncomputable def slack (c : ℝ) (K : ℕ) := c / (8*(2^K+1))
noncomputable def density (c μ : ℝ) (C k : ℕ) := c * μ / (2*(C:ℝ)^k)

theorem error_cost (hc : 0 < c) (hQ : 1 ≤ Q) (hB : Q ≤ B)
    (h : loss b D ((l+1)^9) l * ((l:ℝ)+1) ≤
      2 * slack c K * x * BoxWeight.mass b.A b.k) :
    (2^K + Real.log Q / Real.log B) * loss b D ((l+1)^9) l * l ≤
      c/4 * x * BoxWeight.mass b.A b.k := by
  have hh := Real.log_pos (by exact_mod_cast b.hb : (1:ℝ) < B)
  have hy : 0 ≤ Real.log Q / Real.log B :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hQ)) hh.le
  have hu : Real.log Q / Real.log B ≤ 1 := (div_le_one hh).mpr
    (Real.log_le_log (by exact_mod_cast (show 0 < Q from hQ)) (Nat.cast_le.mpr hB))
  have hm : 0 ≤ BoxWeight.mass b.A b.k := by unfold BoxWeight.mass; positivity
  have hw : 0 ≤ slack c K := by unfold slack; positivity
  by_cases he : 0 ≤ loss b D ((l+1)^9) l
  · rw [mul_assoc]
    refine (mul_le_mul (add_le_add le_rfl hu)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he).trans h)
      (by positivity) (by positivity)).trans_eq ?_
    unfold slack
    field_simp
    ring
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge he))
    (Nat.cast_nonneg _)) (by positivity)

theorem supply (h : Scale b D ((l+1)^9) l Q) (hl : 0 < l) (hj : Z ≤ 2^j)
    (hB : Q ≤ B) (hd : D*2^n ≤ x)
    (hc : 0 < c) (hμ : 0 < μ) (hm : μ ≤ BoxWeight.mass b.A b.k)
    (h1 : BoxDecay.fst * ((l:ℝ)+1)^54 ≤ slack c K * (2:ℝ)^n)
    (h2 : BoxDecay.snd * ((b.C:ℝ)^b.k)^2 ≤ slack c K * μ * ((l:ℝ)+1))
    (hr : 2 * Real.exp 7 * (l * ScoreBand.fee T Y z B K j) ≤ c/4)
    (hp : c*x*BoxWeight.mass b.A b.k ≤ BoxCount.lower b * l) :
    ∃ r : CleanSupply.Raw (x+1) T Z B H,
      density c μ b.C b.k * x/l ≤ (r.I.card:ℝ) := by
  refine BoxEstimate.supply b h hj ?_
  have he := negligible b h.power hd hμ (by unfold slack; positivity) hm h1 h2
  have herr := error_cost b hc (level_pos b h) hB he
  have ha := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (Nat.cast_nonneg x) (hμ.le.trans hm))
  have hs : density c μ b.C b.k * x/l * (b.C:ℝ)^b.k * l ≤
      c/2 * x * BoxWeight.mass b.A b.k := by
    refine le_trans (b := c/2 * x * μ) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hm (by positivity))
    have hb := b.hc
    unfold density
    field_simp
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hl : (0:ℝ) < l)
  unfold BoxCount.bulk
  linarith only [herr,ha,hs,hp]

end BPSW.BoxDensity

#check @BPSW.BoxDensity.error_cost
#check @BPSW.BoxDensity.supply
#print axioms BPSW.BoxDensity.error_cost
#print axioms BPSW.BoxDensity.supply
