import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.PrimeStratum

/-- Select a largest logarithmic stratum and cap its upper endpoint at R. -/
theorem select {I : Finset ℕ} (f : ℕ → ℕ) {B n R : ℕ} (hi : I.Nonempty) (hb : 1 < B)
    (hr : R < B^n) (hf : ∀ i ∈ I, 1 ≤ f i ∧ f i ≤ R) :
    ∃ U ⊆ I, U.Nonempty ∧ I.card ≤ n*U.card ∧
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ ∀ i ∈ U, f i ≤ r ∧ r ≤ B*f i := by
  let A := Finset.range n
  let g (i : ℕ) := Nat.log B (f i)
  have hMaps (i : ℕ) (hiI : i ∈ I) : g i ∈ A :=
    Finset.mem_range.mpr ((Nat.log_lt_iff_lt_pow hb (Nat.ne_of_gt (hf i hiI).1)).mpr
      ((hf i hiI).2.trans_lt hr))
  obtain ⟨i₀,hi₀⟩ := hi
  have hA : A.Nonempty := ⟨g i₀, hMaps i₀ hi₀⟩
  let fibre (j : ℕ) := I.filter fun i => g i = j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image A (fun j => (fibre j).card) hA
  let U := fibre j
  have hSub : U ⊆ I := Finset.filter_subset _ _
  have hSum : (∑ k ∈ A, (fibre k).card) = I.card := by
    simpa [fibre] using
      Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℕ))
  have hCard : I.card ≤ n*U.card := by
    calc
      _ = ∑ k ∈ A, (fibre k).card := hSum.symm
      _ ≤ ∑ _k ∈ A, U.card := Finset.sum_le_sum hj
      _ = _ := by simp [A]
  have hUne : U.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hCard
    exact (not_le_of_gt (Finset.card_pos.mpr ⟨i₀,hi₀⟩)) hCard
  let r := min R (B^(j+1))
  have hR : 1 ≤ R := (hf i₀ hi₀).1.trans (hf i₀ hi₀).2
  have hBpow : 1 ≤ B^(j+1) := pow_pos (by omega : 0 < B) _
  refine ⟨U,hSub,hUne,hCard,r,le_min hR hBpow,min_le_left _ _,?_⟩
  intro i hiU
  obtain ⟨hiI,he⟩ := Finset.mem_filter.mp hiU
  change Nat.log B (f i) = j at he
  have hl := Nat.pow_log_le_self B (Nat.ne_of_gt (hf i hiI).1)
  have hu := Nat.lt_pow_succ_log_self hb (f i)
  rw [he] at hl hu
  refine ⟨le_min (hf i hiI).2 hu.le, (min_le_right _ _).trans ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ hl

end BPSW.PrimeStratum

#check @BPSW.PrimeStratum.select
#print axioms BPSW.PrimeStratum.select
