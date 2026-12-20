import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical

namespace BPSW.PoolScore

/-- A single score selects a positive-weight outcome meeting all four bounds. -/
theorem select {Ω : Type*} [Fintype Ω] (p Z W G L : Ω → ℝ) {U b c m : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hZ : ∀ i, 0 ≤ Z i) (hW : ∀ i, 0 ≤ W i)
    (hG : ∀ i, 0 ≤ G i) (hL : ∀ i, 0 ≤ L i) (hTotal : ∑ i, p i = 1)
    (hU : 0 < U) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (hSize : U ≤ ∑ i, p i * Z i) (hCostW : ∑ i, p i * W i ≤ b*U^2)
    (hCostG : ∑ i, p i * G i ≤ c*U^2) (hCostL : ∑ i, p i * (Z i * L i) ≤ U*m) :
    ∃ i, 0 < p i ∧ U ≤ 4*Z i ∧ W i ≤ 16*b*(Z i)^2 ∧
      G i ≤ 16*c*(Z i)^2 ∧ L i ≤ 4*m := by
  let score (i : Ω) := Z i - W i/(4*b*U) - G i/(4*c*U) - (Z i*L i)/(4*m)
  have hDb : 0 < 4*b*U := by positivity
  have hDc : 0 < 4*c*U := by positivity
  have hDm : 0 < 4*m := by positivity
  have hQuarter {B D : ℝ} (hD : 0 < D) (he : B*4 = U*D)
      (A : ℝ) (hAB : A ≤ B) : A/D ≤ U/4 :=
    (div_le_div_of_nonneg_right hAB hD.le).trans_eq
      ((div_eq_div_iff hD.ne' (by norm_num)).mpr he)
  have hEW := hQuarter hDb (by ring : (b*U^2)*4 = U*(4*b*U)) _ hCostW
  have hEG := hQuarter hDc (by ring : (c*U^2)*4 = U*(4*c*U)) _ hCostG
  have hEL := hQuarter hDm (by ring : (U*m)*4 = U*(4*m)) _ hCostL
  have hSumDiv (f : Ω → ℝ) (d : ℝ) : (∑ i, f i/d) = (∑ i, f i)/d := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hMean : U/4 ≤ ∑ i, p i * score i := by
    dsimp only [score]
    simp_rw [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, hSumDiv]
    linarith only [hSize, hEW, hEG, hEL]
  have hSome : ∃ i, 0 < p i := by
    by_contra! hn
    have hz (i : Ω) : p i = 0 := le_antisymm (hn i) (hp i)
    simp only [hz, Finset.sum_const_zero, zero_ne_one] at hTotal
  have hSelected : ∃ i, 0 < p i ∧ U/4 ≤ score i := by
    by_contra! hn
    obtain ⟨i,hi⟩ := hSome
    have hlt : (∑ j, p j * score j) < ∑ j, p j * (U/4) := by
      refine Finset.sum_lt_sum (fun j _ => ?_)
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn i hi) hi⟩
      rcases (hp j).eq_or_lt with he | hj
      · simp [← he]
      · exact mul_le_mul_of_nonneg_left (hn j hj).le hj.le
    rw [← Finset.sum_mul, hTotal, one_mul] at hlt
    exact (not_lt_of_ge hMean) hlt
  obtain ⟨i,hi,hs⟩ := hSelected
  have hW0 : 0 ≤ W i/(4*b*U) := div_nonneg (hW i) hDb.le
  have hG0 : 0 ≤ G i/(4*c*U) := div_nonneg (hG i) hDc.le
  have hL0 : 0 ≤ (Z i*L i)/(4*m) := div_nonneg (mul_nonneg (hZ i) (hL i)) hDm.le
  dsimp only [score] at hs
  have hSmall : U ≤ 4*Z i := by linarith only [hs,hW0,hG0,hL0]
  have hWi : W i ≤ 16*b*(Z i)^2 := by
    calc
      _ ≤ Z i*(4*b*U) := (div_le_iff₀ hDb).mp (by linarith only [hs,hU,hG0,hL0])
      _ = (4*b*Z i)*U := by ring
      _ ≤ (4*b*Z i)*(4*Z i) := mul_le_mul_of_nonneg_left hSmall (mul_nonneg (by positivity) (hZ i))
      _ = _ := by ring
  have hGi : G i ≤ 16*c*(Z i)^2 := by
    calc
      _ ≤ Z i*(4*c*U) := (div_le_iff₀ hDc).mp (by linarith only [hs,hU,hW0,hL0])
      _ = (4*c*Z i)*U := by ring
      _ ≤ (4*c*Z i)*(4*Z i) := mul_le_mul_of_nonneg_left hSmall (mul_nonneg (by positivity) (hZ i))
      _ = _ := by ring
  have hLi : L i ≤ 4*m := by
    apply le_of_mul_le_mul_left _ (by linarith only [hSmall,hU] : 0 < Z i)
    exact (div_le_iff₀ hDm).mp (by linarith only [hs,hU,hW0,hG0])
  exact ⟨i,hi,hSmall,hWi,hGi,hLi⟩

end BPSW.PoolScore

#check @BPSW.PoolScore.select
#print axioms BPSW.PoolScore.select
