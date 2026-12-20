import BPSW.GramShortVector
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option Elab.async false
set_option exponentiation.threshold 12000

namespace BPSW.GramGridSize

open MinorCase (Data l)
open GramShortVector (L D)

private theorem b_large (d : Data) : 1 ≤ d.b := (by decide : 1 ≤ (2:ℕ)^28).trans d.hb

theorem parameters (d : Data) :
    l d+1 ≤ d.b ∧ d.y ≤ d.b ∧ 20 ≤ d.y ∧ L d * D d ≤ 2^d.y ∧
      d.b^65 ≤ L d ∧ d.b^64 ≤ 2^d.y := by
  obtain ⟨_, _, _, _, _, hn, _, _, _⟩ :=
    MinorPower.sizes ((by decide : (2:ℕ)^14 ≤ 2^28).trans d.hb)
  have hq : l d+1 ≤ d.b := by
    have hc := (MinorCase.len d).2
    omega
  have hyb : d.y ≤ d.b :=
    (Nat.le_of_add_right_le d.box.yhigh).trans
      ((Nat.le_self_pow (by decide : 4 ≠ 0) d.v).trans d.box.vlow)
  have hy20 : 20 ≤ d.y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (by decide : (2:ℕ)^20 ≤ 2^28).trans
      (d.hb.trans ((Nat.le_self_pow (by decide : 4500 ≠ 0) d.b).trans d.hY))
  have hLD : L d * D d ≤ 2^d.y := by
    rw [L, D, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : d.b^65 ≤ L d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = d.b^325 := by rw [← pow_mul]
      _ ≤ d.b^4500 := Nat.pow_le_pow_right (b_large d) (by decide)
      _ ≤ 2^d.y := d.hY
      _ ≤ 2^(((d.y+4)/5)*5) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul, L]
  exact ⟨hq, hyb, hy20, hLD, hL, (Nat.pow_le_pow_right (b_large d) (by decide : 64 ≤ 4500)).trans d.hY⟩

theorem log_bound (d : Data) {m : ℕ} (hlo : d.b^64 < m) (hhi : m ≤ 2^d.y/d.b^64) :
    1 + Real.log (m:ℝ) ≤ 2*(d.b:ℝ) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt hlo
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM : (m:ℝ) ≤ (2:ℝ)^d.y := by
    exact_mod_cast hhi.trans (Nat.div_le_self (2^d.y) (d.b^64))
  have h := Real.log_le_log hmR hM
  rw [Real.log_pow] at h
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at h ⊢
    exact h
  have hylog : (d.y:ℝ)*Real.log 2 ≤ d.y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d.y)
  have hyb : (d.y:ℝ) ≤ d.b := by exact_mod_cast (parameters d).2.1
  have hb : (1:ℝ) ≤ d.b := by exact_mod_cast b_large d
  linarith only [h, hylog, hyb, hb]

theorem minor_arc (d : Data) (ξ : ZMod (ArcTask.modulus d.b))
    (hξ : ξ ∉ MinorKernel.U d.b (2^d.y)) :
    ∃ m : ℕ, d.b^64 < m ∧ m ≤ 2^d.y/d.b^64 ∧
      ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (m:ℤ) →
        (ArcTask.modulus d.b:ℤ) ≤ 2*(m:ℤ)*|h*(ξ.val:ℤ)-k*(ArcTask.modulus d.b:ℤ)| := by
  have hQ : 0 < d.b^64 := pow_pos (Nat.succ_le_iff.mp (b_large d)) _
  have hQY := (parameters d).2.2.2.2.2
  have hG : 0 < ArcTask.modulus d.b := Nat.pos_of_ne_zero (NeZero.ne _)
  have hfac : (d.b^64).factorial ∣ ArcTask.modulus d.b := by
    unfold ArcTask.modulus
    exact dvd_mul_left _ _
  exact GramMinorArc.bound hQ hQY hG hfac ξ hξ

end BPSW.GramGridSize

#check @BPSW.GramGridSize.parameters
#print axioms BPSW.GramGridSize.parameters
#check @BPSW.GramGridSize.log_bound
#print axioms BPSW.GramGridSize.log_bound
#check @BPSW.GramGridSize.minor_arc
#print axioms BPSW.GramGridSize.minor_arc
