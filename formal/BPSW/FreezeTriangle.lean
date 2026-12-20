import BPSW.FreezeBound

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeTriangle


open BPSW.SlotReplace BPSW.ShiftTriangle

variable {N : ℕ} {G D M : Weight} {b f : ℕ → Weight} {A B C ε : ℝ}

theorem difference (hN : 0 < N) (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ y : ℕ, ∑ u ∈ Finset.Icc 1 y, |D u| ≤ C * y)
    (hm : ∀ v ∈ Finset.Icc 1 (2*N), 0 ≤ M v)
    (hb : ∑ v ∈ Finset.Icc 1 (2*N), M v / v ≤ B)
    (hp : ∀ u v : ℕ, 0 < u → 0 < v → N < u*v → u*v ≤ 2*N →
      |b u v - f u v| ≤ M v * ε) :
    |tri N G D b - tri N G D f| ≤ 2*A*C*ε*B := by
  let F (u v : ℕ) := if N < u*v then G (u*v) * D u * (b u v - f u v) else 0
  have hsub : tri N G D b - tri N G D f =
      (1/(N:ℝ)) * ∑ v ∈ Finset.Icc 1 (2*N), ∑ u ∈ Finset.Icc 1 (2*N/v), F u v := by
    rw [tri,tri,← mul_sub,← TerminalRows.flip (2*N) F,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold F
    split <;> simp only [mul_sub,sub_zero]
  let L := A*ε*C*(↑(2*N:ℕ):ℝ)
  have hL : 0 ≤ L := by unfold L; positivity

  have hrow (v : ℕ) (hv : v ∈ Finset.Icc 1 (2*N)) :
      |∑ u ∈ Finset.Icc 1 (2*N/v), F u v| ≤ L*(M v / v) := by
    have hv' := (Finset.mem_Icc.mp hv).1
    have hm' := hm v hv
    have hq : (↑(2*N/v:ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)/v := by
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (2*N) v)
    calc
      _ ≤ ∑ u ∈ Finset.Icc 1 (2*N/v), |F u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.Icc 1 (2*N/v), A * (M v * ε) * |D u| := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hu',hx⟩ := Finset.mem_Icc.mp hu
        have h := (Nat.le_div_iff_mul_le hv').mp hx
        unfold F
        split
        · next h0 =>
          rw [abs_mul,abs_mul,mul_right_comm A]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hg _ (Finset.mem_Ioc.mpr ⟨h0,h⟩))
            (abs_nonneg _)) (hp u v hu' hv' h0 h) (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
      _ ≤ A * (M v * ε) * (C * ((↑(2*N:ℕ):ℝ)/v)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hd _).trans (mul_le_mul_of_nonneg_left hq hc))
          (by positivity)
      _ = _ := by unfold L; ring
  rw [hsub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow)
  rw [← Finset.mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hb hL))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  unfold L
  push_cast
  field_simp

end BPSW.FreezeTriangle

#check @BPSW.FreezeTriangle.difference
#print axioms BPSW.FreezeTriangle.difference
