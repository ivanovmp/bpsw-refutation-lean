import BPSW.MassClass
import BPSW.ShortTruncate

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.SlotEuler

private noncomputable def factor (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)^2

private theorem telescoping (n : ℕ) :
    (∏ i ∈ Finset.range n, factor (i+2)) =
      ((n : ℝ)+2) / (2*((n : ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, factor]
    push_cast
    field_simp
    ring

private theorem lower_product (S : Finset ℕ) (w : ℕ)
    (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ w) :
    (1/2 : ℝ) ≤ ∏ p ∈ S, factor p := by
  let n := w+1-2
  let T := (Finset.range n).image (fun i => i+2)
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hl, hh⟩ := hs p hp
    exact Finset.mem_image.mpr ⟨p-2, Finset.mem_range.mpr (by unfold n; omega), by omega⟩
  have hprod : (∏ p ∈ T, factor p) = ((n:ℝ)+2) / (2*((n:ℝ)+1)) := by
    unfold T
    rw [Finset.prod_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
    exact telescoping n
  calc
    _ ≤ ∏ p ∈ T, factor p := by
      rw [hprod]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_le_one hsub
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        have h : (1:ℝ) ≤ (↑(i+2:ℕ):ℝ)^2 :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ i+2 by omega))
        exact sub_nonneg.mpr (div_le_one_of_le₀ h (zero_le_one.trans h))
      · intro p _ _
        exact sub_le_self _ (by positivity)

theorem upper {w : ℕ} (hw : 1 < w) :
    0 < MassClass.V w ∧ 1 / MassClass.V w ≤ 4 * (1 + 48 * Real.log w) := by
  let S := PrimeMask.mask 1 w
  have hprime : MasterCrt.Primes S := PrimeMask.prime 1 w
  have hle (p : ℕ) (hp : p ∈ S) : p ≤ w := (PrimeMask.mem.mp hp).2.1
  have hpos : 0 < MassClass.V w := by
    unfold MassClass.V ShortPair.model
    exact Finset.prod_pos fun p hp =>
      sub_pos.mpr ((PrimeMask.limits hp).2.1.trans_lt (by norm_num))
  have hprod : (∏ p ∈ S, factor p) = MassClass.V w * ShortLogMoment.mass S := by
    change (∏ p ∈ S, factor p) =
      (∏ p ∈ S, (1 - 1/(p:ℝ))) * ∏ p ∈ S, (1 + 1/(p:ℝ))
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    unfold factor
    rw [← one_div_pow]
    ring
  have hl := lower_product S w (fun p hp => ⟨(hprime p hp).two_le, hle p hp⟩)
  rw [hprod] at hl
  have hb := hl.trans (mul_le_mul_of_nonneg_left (ShortTruncate.mertens hw hprime hle) hpos.le)
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  linarith only [hb]

end BPSW.SlotEuler

#check @BPSW.SlotEuler.upper
#print axioms BPSW.SlotEuler.upper
