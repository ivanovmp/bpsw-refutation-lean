import BPSW.NegFifteenFullNeighbours

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.PaidSeparate

/-- Within the indicated size range, a selector prime divides neither
neighbor of a second member of the same residue class. -/
theorem separate {p q : ℕ} (hp : p.Prime) (hr : NegFifteenFullNeighbours.Residues p)
    (hq : NegFifteenFullNeighbours.Residues q) (h : q+1 < 4*p) :
    ¬p ∣ q-1 ∧ ¬p ∣ q+1 := by
  have hp8 := hr.1
  have hq8 := hq.1
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hc2 : Nat.Coprime 2 p := hpOdd.coprime_two_left
  have hc4 : Nat.Coprime 4 p := hc2.pow_left 2
  constructor
  · intro hd
    have hFour : 4 ∣ q-1 := by omega
    have hDvd := hc4.mul_dvd_of_dvd_of_dvd hFour hd
    have hLe := Nat.le_of_dvd (by omega : 0 < q-1) hDvd
    omega
  · intro hd
    have hEven : 2 ∣ q+1 := by omega
    obtain ⟨k,hk⟩ := hc2.mul_dvd_of_dvd_of_dvd hEven hd
    have hk0 : 0 < k := by
      by_contra! hZero
      simp [show k = 0 by omega] at hk
    have hk2 : k < 2 := by
      by_contra! hTwo
      have hMul := Nat.mul_le_mul_left (2*p) hTwo
      have hEq : 2*p*2 = 4*p := by omega
      omega
    rw [show k = 1 by omega, mul_one] at hk
    omega

end BPSW.PaidSeparate

#check @BPSW.PaidSeparate.separate
#print axioms BPSW.PaidSeparate.separate
