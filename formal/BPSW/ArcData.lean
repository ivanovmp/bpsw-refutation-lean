import BPSW.ArcWeight
import BPSW.ArcError

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcData


open BPSW.ArcBox BPSW.ArcNode

structure Cell (b X Y L : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop where
  hb : 1 ≤ b
  hx : X = 2^b
  hl : 0 < L
  hL : X ≤ 4*L
  hY : 0 < Y
  ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y
  hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v)
  hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X
  lo : ∀ u ∈ S, ∀ v ∈ T, L ≤ u*v
  short : ∃ R : ℕ, R^2 ≤ X ∧ (S ⊆ Finset.Icc 1 R ∨ T ⊆ Finset.Icc 1 R)
  hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4

variable {b X Y L : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

theorem log_bounds (hY : 0 < Y) (hL : 0 < L) (x : Triple)
    (h : Y*L ≤ num x) (h' : num x ≤ 8*(Y*L)) :
    0 < num x ∧ 0 ≤ logPt Y L x ∧ logPt Y L x ≤ 3 := by
  have hn := lt_of_lt_of_le (Nat.mul_pos hY hL) h
  have hp : (0:ℝ) < Y*(L:ℝ) := by positivity
  have h1 : (Y:ℝ)*L ≤ num x := by exact_mod_cast h
  have h2 : (num x:ℝ) ≤ 8*((Y:ℝ)*L) := by exact_mod_cast h'
  refine ⟨hn,Real.log_nonneg ((one_le_div hp).mpr h1),?_⟩
  apply (Real.log_le_iff_le_exp (by positivity : 0 < (num x:ℝ) / (Y * (L:ℝ)))).mpr
  refine ((div_le_iff₀ hp).mpr h2).trans ?_
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 3
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact he

theorem valid (d : Cell b X Y L A S T D B) (x : Triple) (hx : x ∈ box A S T) :
    0 < num x ∧ 0 ≤ logPt Y L x ∧ logPt Y L x ≤ 3 := by
  obtain ⟨ha,hv⟩ := Finset.mem_product.mp hx
  obtain ⟨hu,hv'⟩ := Finset.mem_product.mp hv
  obtain ⟨hl,hh⟩ := d.ha _ ha
  exact log_bounds d.hY d.hl x (Nat.mul_le_mul hl (d.lo _ hu _ hv'))
    ((Nat.mul_le_mul hh.le ((d.hu _ hu _ hv').2.trans d.hL)).trans_eq (by ring))

end BPSW.ArcData

#check @BPSW.ArcData.log_bounds
#check @BPSW.ArcData.valid
#print axioms BPSW.ArcData.log_bounds
#print axioms BPSW.ArcData.valid
