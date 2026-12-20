import BPSW.StairEndpoint
import BPSW.StairBand

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.TagGeometry

theorem bounds {b k q i j : ℕ} (he : Even b) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k)
    (hi : i ∈ StairPartition.indices b k) (hj : j < (2:ℕ)^q) :
    let N : ℕ := 2^(b-1)
    let H : ℕ := 2^i
    let a := StairGrid.edge H (2^q) j
    let c := StairGrid.edge H (2^q) (j+1)
    let V := N/a
    let B := 2*N/c
    H ≤ a ∧ a < c ∧ c ≤ 2*H ∧ V ≤ B ∧ B ≤ 2*V ∧
      N ≤ 2*H*V ∧ H*V ≤ N ∧ 2^k ≤ H ∧ 2^k ≤ V ∧
      (2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) := by
  let N : ℕ := 2^(b-1)
  let H : ℕ := 2^i
  let J : ℕ := 2^(b-1-i)
  let Q : ℕ := 2^q
  let a := StairGrid.edge H Q j
  let c := StairGrid.edge H Q (j+1)
  let V := N/a
  let B := 2*N/c
  change H ≤ a ∧ a < c ∧ c ≤ 2*H ∧ V ≤ B ∧ B ≤ 2*V ∧
    N ≤ 2*H*V ∧ H*V ≤ N ∧ 2^k ≤ H ∧ 2^k ≤ V ∧
    (2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
  obtain ⟨hNJ, hH, hJ, _, _⟩ := StairBand.bounds hk hi
  change N = H*J at hNJ
  change 2^k ≤ H at hH
  change 2*2^k ≤ J at hJ
  have hki : k ≤ i := by
    simp only [StairPartition.indices, Finset.mem_union, Finset.mem_Ico] at hi
    omega
  have hQ : Q ∣ H := pow_dvd_pow 2 (hq.trans hki)
  have h2Q : 2*Q ≤ J := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hq)).trans hJ
  have hHp : 0 < H := Nat.pow_pos (by decide)
  obtain ⟨hHa, hac, hcH, _⟩ := StairGrid.limits hHp hQ hj
  change H ≤ a at hHa
  change a < c at hac
  change c ≤ 2*H at hcH
  obtain ⟨hJV, hVJ, hJB, hBV⟩ := StairEndpoint.bounds hHp hNJ h2Q hQ hj
  change J ≤ 2*V at hJV
  change V ≤ J at hVJ
  change J ≤ B at hJB
  change B ≤ 2*V at hBV
  have hNV : N ≤ 2*H*V := calc
    _ = H*J := hNJ
    _ ≤ H*(2*V) := Nat.mul_le_mul_left H hJV
    _ = _ := by ring
  have hVN : H*V ≤ N := by
    rw [hNJ]
    exact Nat.mul_le_mul_left H hVJ
  have hkV : 2^k ≤ V := Nat.le_of_mul_le_mul_left (hJ.trans hJV) (by decide : 0 < 2)
  exact ⟨hHa, hac, hcH, hVJ.trans hJB, hBV, hNV, hVN, hH, hkV,
    StairBand.separated hk hi he hVJ hJV⟩

end BPSW.TagGeometry

#check @BPSW.TagGeometry.bounds
#print axioms BPSW.TagGeometry.bounds
