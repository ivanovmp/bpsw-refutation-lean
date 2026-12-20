import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.StairGeometry

theorem endpoints {N H J a c : ℕ} (ha : 0 < a) (hac : a < c)
    (hN : N = H*J) (hHa : H ≤ a) (hcH : c ≤ 2*H)
    (hround : a ≤ (c-a)*(2*(N/a)+1)) :
    N/a ≤ J ∧ J ≤ 2*N/c ∧ 2*N/c ≤ 2*(N/a) := by
  let V := N/a
  let B := 2*N/c
  change V ≤ J ∧ J ≤ B ∧ B ≤ 2*V
  have hc : 0 < c := ha.trans hac
  have hNa : N ≤ J*a := calc
    _ = J*H := by rw [hN, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left J hHa
  have hV : V ≤ J := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha).mpr
    (hNa.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self J) ha)))
  have hB : J ≤ B := (Nat.le_div_iff_mul_le hc).mpr (calc
    _ ≤ J*(2*H) := Nat.mul_le_mul_left J hcH
    _ = _ := by rw [hN]; ring)
  have he : N < (V+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self V)
  have hcb : 2*((V+1)*a) ≤ (2*V+1)*c := calc
    _ = (2*V+1)*a+a := by ring
    _ ≤ (2*V+1)*a+(c-a)*(2*V+1) := Nat.add_le_add_left hround _
    _ = (2*V+1)*(a+(c-a)) := by ring
    _ = _ := by rw [show a+(c-a) = c by omega]
  exact ⟨hV, hB, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc).mpr
    ((Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 2)).trans_le hcb))⟩

theorem inside {N a c u v : ℕ} (ha : 0 < a) (hac : a < c) (hu : a < u) (huc : u ≤ c)
    (hv : v ∈ Finset.Ioc (N/a) (2*N/c)) :
    N < u*v ∧ u*v ≤ 2*N := by
  obtain ⟨hvl, hvu⟩ := Finset.mem_Ioc.mp hv
  have hN : N < a*v := by
    simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul ha).mp hvl
  have hX : c*v ≤ 2*N := by
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le (ha.trans hac)).mp hvu
  exact ⟨hN.trans_le (Nat.mul_le_mul_right v hu.le),
    (Nat.mul_le_mul_right v huc).trans hX⟩

theorem outside {N a c Q u v : ℕ} (ha : 0 < a) (hac : a < c) (hQ : 0 < Q)
    (hwidth : Q*(c-a) ≤ a) (hu : a < u) (huc : u ≤ c)
    (_hlo : N < u*v) (hhi : u*v ≤ 2*N) (hv : v ∉ Finset.Ioc (N/a) (2*N/c)) :
    (v ≤ N/a ∧ Q*(u*v-N) ≤ N) ∨ (2*N/c < v ∧ Q*(2*N-u*v) < 2*N) := by
  by_cases hv' : v ≤ N/a
  · have hav : a*v ≤ N := by
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le ha).mp hv'
    have hleft : u*v - N ≤ (u-a)*v := by
      rw [Nat.sub_mul]
      omega
    refine Or.inl ⟨hv', ?_⟩
    calc
      _ ≤ Q*((u-a)*v) := Nat.mul_le_mul_left Q hleft
      _ = (Q*(u-a))*v := by ring
      _ ≤ a*v := Nat.mul_le_mul_right v
        ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_right huc a)).trans hwidth)
      _ ≤ _ := hav
  · have hvB : 2*N/c < v := lt_of_not_ge fun h => hv (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hv', h⟩)
    have hcv : 2*N < c*v := by
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul (ha.trans hac)).mp hvB
    have hright : 2*N - u*v < (c-u)*v := by
      rw [Nat.sub_mul]
      omega
    refine Or.inr ⟨hvB, ?_⟩
    calc
      _ < Q*((c-u)*v) := Nat.mul_lt_mul_of_pos_left hright hQ
      _ = (Q*(c-u))*v := by ring
      _ ≤ a*v := Nat.mul_le_mul_right v
        ((Nat.mul_le_mul_left Q (Nat.sub_le_sub_left hu.le c)).trans hwidth)
      _ ≤ _ := (Nat.mul_le_mul_right v hu.le).trans hhi

end BPSW.StairGeometry

#check @BPSW.StairGeometry.endpoints
#check @BPSW.StairGeometry.inside
#check @BPSW.StairGeometry.outside
#print axioms BPSW.StairGeometry.endpoints
#print axioms BPSW.StairGeometry.inside
#print axioms BPSW.StairGeometry.outside
