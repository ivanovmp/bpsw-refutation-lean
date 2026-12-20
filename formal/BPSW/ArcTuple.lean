import BPSW.ArcMass
import Mathlib.Data.Fintype.BigOperators

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.ArcTuple

variable {ι : Type*} [Fintype ι]

/-- An arbitrary common center is allowed to depend on the entire tuple.
Conditioning on the first entry saves a covering of the circle. -/
theorem count_le (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ}
    (hq : 0 < q) (h : ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    {s : ℕ} (T : Finset (Fin (s + 1) → ι))
    (ht : ∀ u ∈ T, ∃ w : ℂ, ∀ k, (q : ℝ) * ‖z (u k) - w‖ ≤ 1 / 20) :
    (T.card : ℝ) * (q : ℝ) ^ s ≤
      (Fintype.card ι : ℝ) * (4 * (Fintype.card ι : ℝ)) ^ s := by
  let U (i : ι) := Finset.univ.filter fun d => (q : ℝ) * ‖z d - z i‖ ≤ 1 / 10
  have bound (i : ι) := ArcMass.card_le z hz hq h (z i) (hz i) (U i)
    (fun _ hd => (Finset.mem_filter.mp hd).2)
  let V (i : ι) := T.filter fun u => u 0 = i
  have sz (i : ι) : (V i).card ≤ (U i).card ^ s := by
    let tail (u : Fin (s + 1) → ι) (k : Fin s) := u k.succ
    have mem (u) (hu : u ∈ V i) :
        tail u ∈ Fintype.piFinset (fun _ : Fin s => U i) := by
      obtain ⟨hu', h0⟩ := Finset.mem_filter.mp hu
      obtain ⟨w, hw⟩ := ht u hu'
      apply Fintype.mem_piFinset.mpr
      intro k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← h0]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
        (z (tail u k)) w (z (u 0))) (Nat.cast_nonneg q)).trans ?_
      rw [mul_add, norm_sub_rev w]
      exact (add_le_add (hw k.succ) (hw 0)).trans (by norm_num)
    have inj : Set.InjOn tail ↑(V i) := by
      intro u hu v hv he
      funext k
      refine Fin.cases ?_ (fun d => congrFun he d) k
      exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    simpa using Finset.card_le_card_of_injOn tail mem inj
  have maps (u) (_ : u ∈ T) := Finset.mem_univ (u 0)
  have hc : T.card = ∑ i, (V i).card := by
    simpa [V] using (Finset.sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))).symm
  rw [hc, Nat.cast_sum, Finset.sum_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ((U i).card : ℝ) ^ s * (q : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast sz i) (by positivity)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (bound i) _

end BPSW.ArcTuple

#check @BPSW.ArcTuple.count_le
#print axioms BPSW.ArcTuple.count_le
