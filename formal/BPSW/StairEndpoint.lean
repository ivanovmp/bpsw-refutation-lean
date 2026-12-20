import BPSW.StairGrid
import BPSW.StairGeometry

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.StairEndpoint

theorem bounds {H J N Q j : ℕ} (hH : 0 < H) (hN : N = H*J) (hJ : 2*Q ≤ J)
    (hQ : Q ∣ H) (hj : j < Q) :
    let a := StairGrid.edge H Q j
    let c := StairGrid.edge H Q (j+1)
    J ≤ 2*(N/a) ∧ N/a ≤ J ∧ J ≤ 2*N/c ∧ 2*N/c ≤ 2*(N/a) := by
  let a := StairGrid.edge H Q j
  let c := StairGrid.edge H Q (j+1)
  let V := N/a
  change J ≤ 2*V ∧ V ≤ J ∧ J ≤ 2*N/c ∧ 2*N/c ≤ 2*V
  obtain ⟨hHa, hac, hcH, hdiff⟩ := StairGrid.limits hH hQ hj
  change H ≤ a at hHa
  change a < c at hac
  change c ≤ 2*H at hcH
  change Q*(c-a) = H at hdiff
  have ha : 0 < a := hH.trans_le hHa
  have hwidth : 2*H ≤ (c-a)*J := calc
    _ = (c-a)*(2*Q) := by rw [← hdiff]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hJ
  have hband : (J+1)*a ≤ 2*N := calc
    _ = J*a+a := by ring
    _ ≤ J*a+(c-a)*J := Nat.add_le_add_left (hac.le.trans (hcH.trans hwidth)) _
    _ = J*(a+(c-a)) := by ring
    _ = J*c := by rw [show a+(c-a) = c by omega]
    _ ≤ J*(2*H) := Nat.mul_le_mul_left _ hcH
    _ = _ := by rw [hN]; ring
  have he : N < (V+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self V)
  have hJV : J ≤ 2*V := by
    apply le_of_not_gt
    intro ht
    have hmul : (2*(V+1))*a ≤ (J+1)*a := Nat.mul_le_mul_right _ (by omega)
    have hlow : 2*N < (2*(V+1))*a := calc
      _ < 2*((V+1)*a) := Nat.mul_lt_mul_of_pos_left he (by decide)
      _ = _ := by ring
    exact (not_lt_of_ge (hmul.trans hband)) hlow
  have hround : a ≤ (c-a)*(2*V+1) :=
    (hac.le.trans (hcH.trans hwidth)).trans
      (Nat.mul_le_mul_left _ (hJV.trans (Nat.le_succ _)))
  exact ⟨hJV, StairGeometry.endpoints ha hac hN hHa hcH hround⟩

end BPSW.StairEndpoint

#check @BPSW.StairEndpoint.bounds
#print axioms BPSW.StairEndpoint.bounds
