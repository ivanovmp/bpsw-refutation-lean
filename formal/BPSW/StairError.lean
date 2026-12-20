import BPSW.StairGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairError


open BPSW.StairGrid

variable {N H J Q a c u : ℕ} {F : ℕ → ℕ → ℝ} {D : ℕ → ℝ} {A : ℝ}

noncomputable def piece (N a c : ℕ) (F : ℕ → ℕ → ℝ) (u : ℕ) :=
  ∑ v ∈ Finset.Ioc (N/a) (2*N/c), F u v

noncomputable def full (N : ℕ) (F : ℕ → ℕ → ℝ) (u : ℕ) :=
  ∑ v ∈ Finset.Ioc (N/u) (2*N/u), F u v

theorem inner (hN : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J) (hq : 0 < Q)
    (hHa : H ≤ a) (hu : a < u) (huc : u ≤ c) (hw : Q*(c-a) ≤ a)
    (ha : 0 ≤ A) (hf : ∀ v ∈ Finset.Ioc (N/u) (2*N/u), |F u v| ≤ A) :
    |full N F u - piece N a c F u| ≤ 4*(J:ℝ)/Q * A := by
  let S := Finset.Ioc (N/u) (2*N/u)
  let T := Finset.Ioc (N/a) (2*N/c)
  have he : T ⊆ S := Finset.Ioc_subset_Ioc
    (Nat.div_le_div_left hu.le (hh.trans_le hHa)) (Nat.div_le_div_left huc ((hh.trans_le hHa).trans hu))
  have hc : ((S \ T).card:ℝ) ≤ 4*(J:ℝ)/Q := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast StairGap.omitted hN hh hQ hHa hu huc hw

  rw [full,piece,← Finset.sum_sdiff_eq_sub he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := S \ T) (fun v hv => hf v (Finset.mem_sdiff.mp hv).1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc ha

noncomputable def rectangles (N H Q : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ j ∈ Finset.range Q, ∑ u ∈ strip H Q j,
    piece N (edge H Q j) (edge H Q (j+1)) F u

theorem band (hN : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J) (hq : 0 < Q) (hd : Q ∣ H)
    (ha : 0 ≤ A) (hf : ∀ u ∈ Finset.Ioc H (2*H), ∀ v ∈ Finset.Ioc (N/u) (2*N/u),
      |F u v| ≤ A * |D u|)
    (hs : ∑ u ∈ Finset.Icc 1 (2*H), |D u| ≤ 9 * (↑(2*H:ℕ):ℝ)) :
    |(∑ u ∈ Finset.Ioc H (2*H), full N F u) - rectangles N H Q F| ≤
      72*A*N/Q := by
  let L := 4*(J:ℝ)/Q
  calc
    _ ≤ ∑ u ∈ Finset.Ioc H (2*H), L * (A * |D u|) := by
      rw [bands hd,bands hd,rectangles,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [← Finset.sum_sub_distrib]
      obtain ⟨hl,_,hr,he⟩ := limits hh hd (Finset.mem_range.mp hj)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      obtain ⟨hu',hu''⟩ := Finset.mem_Ioc.mp hu
      exact inner hN hh hQ hq hl hu' hu'' (he.le.trans hl) (by positivity)
        (hf u (Finset.Ioc_subset_Ioc hl hr hu))
    _ ≤ L * (A * (9 * (↑(2*H:ℕ):ℝ))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold L; positivity)
      apply mul_le_mul_of_nonneg_left _ ha
      refine le_trans ?_ hs
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1,
          (Finset.mem_Ioc.mp hi).2⟩) (fun _ _ _ => abs_nonneg _)
    _ = _ := by unfold L; rw [hN]; push_cast; ring

end BPSW.StairError

#check @BPSW.StairError.inner
#check @BPSW.StairError.band
#print axioms BPSW.StairError.inner
#print axioms BPSW.StairError.band
