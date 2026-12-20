import BPSW.PrimeBand
import BPSW.PrimeMask

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.PrimeMask BPSW.ShortPair BPSW.PrimeModel

namespace BPSW.MassBand

private theorem product_loss {S : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - model S f ≤ ∑ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp [model]
  | @insert p S hp ih =>
    have hp0 := (h p (Finset.mem_insert_self _ _)).1
    have hs (q : ℕ) (hq : q ∈ S) := h q (Finset.mem_insert_of_mem hq)
    have hprod : model S f ≤ 1 := by
      unfold model
      calc
        _ ≤ ∏ _q ∈ S, (1 : ℝ) :=
          Finset.prod_le_prod (fun q hq => sub_nonneg.mpr (hs q hq).2)
            (fun q hq => sub_le_self _ (hs q hq).1)
        _ = 1 := Finset.prod_const_one
    rw [model, Finset.prod_insert hp, Finset.sum_insert hp]
    change 1 - (1 - f p) * model S f ≤ f p + ∑ q ∈ S, f q
    calc
      _ = f p * model S f + (1 - model S f) := by ring
      _ ≤ f p * 1 + ∑ q ∈ S, f q :=
        add_le_add (mul_le_mul_of_nonneg_left hprod hp0) (ih hs)
      _ = _ := by rw [mul_one]

theorem upper (t j : ℕ) (ht : 1 < t) :
    model (mask 1 t) inv - model (mask 1 (t * 2^j)) inv ≤
      model (mask 1 t) inv * ((j : ℝ) * (3528 / Real.log t)) := by
  let A := mask 1 t
  let B := mask 1 (t * 2^j)
  have htB : t ≤ t * 2^j := Nat.le_mul_of_pos_right _ (by positivity)
  have hab : A ⊆ B := by
    intro p hp
    obtain ⟨hpp, hpt, hp1⟩ := PrimeMask.mem.mp hp
    exact PrimeMask.mem.mpr ⟨hpp, hpt.trans htB, hp1⟩
  have hmodel : model B inv = model A inv * model (B \ A) inv := by
    calc
      _ = model (A ∪ (B \ A)) inv := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hab]
      _ = _ := by simp only [model, Finset.prod_union Finset.disjoint_sdiff]
  have hBounds : ∀ p ∈ B \ A, 0 ≤ inv p ∧ inv p ≤ 1 := fun p hp =>
    ⟨(limits (Finset.mem_sdiff.mp hp).1).1,
      (limits (Finset.mem_sdiff.mp hp).1).2.1.trans (by norm_num)⟩
  have hSeries : (∑ p ∈ B \ A, inv p) ≤ (j : ℝ) * (3528 / Real.log t) := by
    have h := PrimeBand.upper (Z := t) (m := 1) (S := B \ A) 0 ht (by decide)
      (by simpa using ht.le) j (by
        intro p hp
        obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hpp, hpt, hp1⟩ := PrimeMask.mem.mp hpB
        have hlt : t < p := lt_of_not_ge fun h => hpA (PrimeMask.mem.mpr ⟨hpp, h, hp1⟩)
        exact ⟨hpp, hlt, hpt, Nat.modEq_one⟩)
    simpa [inv] using h
  have hA : 0 ≤ model A inv := by
    unfold model
    exact Finset.prod_nonneg fun p hp =>
      sub_nonneg.mpr ((limits hp).2.1.trans (by norm_num))
  change model A inv - model B inv ≤ _
  calc
    _ = model A inv * (1 - model (B \ A) inv) := by rw [hmodel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((product_loss hBounds).trans hSeries) hA

end BPSW.MassBand

#check @BPSW.MassBand.upper
#print axioms BPSW.MassBand.upper
