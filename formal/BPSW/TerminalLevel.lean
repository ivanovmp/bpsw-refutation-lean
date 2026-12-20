import BPSW.TerminalAverage

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean

namespace BPSW.TerminalLevel


open BPSW.SlotTelescoping BPSW.SlotValue BPSW.TerminalPrefix BPSW.TerminalProductLip
variable {m t j R : ℕ} {l a : List ℕ}

noncomputable def L (R j : ℕ) := (↑(min j R):ℝ) * (R*C R)

theorem nonneg (R j : ℕ) : 0 ≤ L R j :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (C_nonneg R))

theorem variation (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1)) :
    |level e (tests p R m) (j+1) l - level e (tests p R t) (j+1) a| ≤
      L R j * D m t (j+1) l a / j := by
  induction j generalizing l a with
  | zero => simp [level]
  | succ j ih =>
    have h := TerminalAverage.average hm ht (nonneg R j) hl ha
      (fun _ hl' _ ha' => ih hl' ha')
    rw [level,level,add_sub_add_comm]
    have hd : 0 ≤ D m t (j+2) l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hj : R ≤ j
    · rw [TerminalVanish.vanish (by omega : R ≤ j+2) hm hR hl,
        TerminalVanish.vanish (by omega : R ≤ j+2) ht hR ha,sub_self,add_zero]
      simpa only [L,min_eq_right hj,min_eq_right (by omega : R ≤ j+1)] using h
    have hc := TerminalProductLip.lip (p := p) hR hm ht hl ha
    have he : L R (j+1) = L R j + R*C R := by
      simp only [L,min_eq_left (by omega : j+1 ≤ R),min_eq_left (by omega : j ≤ R),
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_add_le _ _).trans ((add_le_add h hc).trans ?_)
    rw [he,add_mul,add_div]
    refine add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_comm (C R * _),mul_assoc (↑R:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (mul_nonneg (C_nonneg R) hd)

theorem uniform (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1)) :
    |level e (tests p R m) (j+1) l - level e (tests p R t) (j+1) a| ≤
      L R R * D m t (j+1) l a / j := by
  refine (variation p e hR hm ht hl ha).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
  rw [L,L,min_self]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
    (mul_nonneg (Nat.cast_nonneg _) (C_nonneg R))

end BPSW.TerminalLevel

#check @BPSW.TerminalLevel.nonneg
#check @BPSW.TerminalLevel.variation
#check @BPSW.TerminalLevel.uniform
#print axioms BPSW.TerminalLevel.nonneg
#print axioms BPSW.TerminalLevel.variation
#print axioms BPSW.TerminalLevel.uniform
