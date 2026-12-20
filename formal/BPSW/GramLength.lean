import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.GramLength

theorem exists_length {Q V u j : ℕ} (hj : 2 ≤ j) (hq : 4 ≤ Q)
    (hV : Q^(32*j) ≤ V) (hu : V ≤ u^3) (hu' : u ≤ V^j) :
    ∃ L : ℕ, Q ≤ L ∧ L ≤ V ∧ V^j*Q^(4*j) < u*(2*L)^j ∧ u*L^j ≤ V^j*Q^(4*j) := by
  have hQ : 0 < Q := by omega
  have hQV : Q ≤ V := calc
    Q = Q^1 := (pow_one Q).symm
    _ ≤ Q^(32*j) := Nat.pow_le_pow_right hQ (by omega)
    _ ≤ _ := hV
  have hQpow : Q^(4*j) < u := by
    by_contra hn
    have huQ : u ≤ Q^(4*j) := le_of_not_gt hn
    have hbad : u^3 < V := calc
      _ ≤ (Q^(4*j))^3 := Nat.pow_le_pow_left huQ _
      _ = Q^((4*j)*3) := (pow_mul _ _ _).symm
      _ < Q^(32*j) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ V := hV
    exact (not_lt_of_ge hu) hbad
  let S := (Finset.Icc Q V).filter (fun L => u*L^j ≤ V^j*Q^(4*j))
  have hQmem : Q ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQV⟩,
      Nat.mul_le_mul hu' (Nat.pow_le_pow_right hQ (by omega))⟩
  let hS : S.Nonempty := ⟨Q, hQmem⟩
  let L := S.max' hS
  have hL : L ∈ S := Finset.max'_mem S hS
  obtain ⟨hLrange, hLcost⟩ := Finset.mem_filter.mp hL
  obtain ⟨hQL, hLV⟩ := Finset.mem_Icc.mp hLrange
  have hLlt : L < V := by
    refine lt_of_le_of_ne hLV ?_
    intro he
    have hV₀ := hQ.trans_le hQV
    have hbad : V^j*Q^(4*j) < u*V^j := by
      rw [mul_comm (V^j) (Q^(4*j))]
      exact Nat.mul_lt_mul_of_pos_right hQpow (Nat.pow_pos hV₀)
    rw [he] at hLcost
    exact (not_lt_of_ge hLcost) hbad
  have hnext : V^j*Q^(4*j) < u*(L+1)^j := by
    apply lt_of_not_ge
    intro hsuc
    have hmem : L+1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hLlt⟩, hsuc⟩
    have hle : L+1 ≤ L := Finset.le_max' S (L+1) hmem
    omega
  exact ⟨L, hQL, hLV, hnext.trans_le
    (Nat.mul_le_mul_left u (Nat.pow_le_pow_left (by omega) _)), hLcost⟩

end BPSW.GramLength

#check @BPSW.GramLength.exists_length
#print axioms BPSW.GramLength.exists_length