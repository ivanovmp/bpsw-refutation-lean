import BPSW.StairPartition

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.StairBand

private theorem indices_cases {b k i : ℕ} (hi : i ∈ StairPartition.indices b k) :
    (k ≤ i ∧ i < b/2-k) ∨ (b/2+k ≤ i ∧ i < b-k-1) := by
  simpa only [StairPartition.indices, Finset.mem_union, Finset.mem_Ico] using hi

theorem bounds {b k i : ℕ} (hk : 2*k+2 ≤ b/2) (hi : i ∈ StairPartition.indices b k) :
    let H : ℕ := 2^i
    let N : ℕ := 2^(b-1)
    let J : ℕ := 2^(b-1-i)
    N = H*J ∧ 2^k ≤ H ∧ 2*2^k ≤ J ∧ H ≤ 2^b ∧ 2*H ≤ 2*N := by
  have hc := indices_cases hi
  have hil : k ≤ i := by omega
  have hiu : i ≤ b-1 := by omega
  have hj : k+1 ≤ b-1-i := by omega
  change (2:ℕ)^(b-1) = 2^i * 2^(b-1-i) ∧ 2^k ≤ 2^i ∧ 2*2^k ≤ 2^(b-1-i) ∧
    2^i ≤ 2^b ∧ 2*2^i ≤ 2*2^(b-1)
  refine ⟨?_, Nat.pow_le_pow_right (by decide) hil, ?_,
    Nat.pow_le_pow_right (by decide) (by omega),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hiu)⟩
  · rw [← pow_add, show i+(b-1-i) = b-1 by omega]
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hj

theorem separated {b k i V : ℕ} (hk : 2*k+2 ≤ b/2) (hi : i ∈ StairPartition.indices b k)
    (he : Even b) (hV : V ≤ 2^(b-1-i)) (hJ : 2^(b-1-i) ≤ 2*V) :
    (2:ℕ)^(2*k)*2^i ≤ V ∨ 2^(2*k)*V ≤ 2^i := by
  have hb : 2*(b/2) = b := by
    obtain ⟨q, hq⟩ := he
    omega
  rcases indices_cases hi with h | h
  · left
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = (2:ℕ)^(2*k+i+1) := by rw [← pow_add, pow_succ']
      _ ≤ 2^(b-1-i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := hJ
  · right
    calc
      _ ≤ (2:ℕ)^(2*k)*2^(b-1-i) := Nat.mul_le_mul_left _ hV
      _ = 2^(2*k+(b-1-i)) := (pow_add 2 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.StairBand

#check @BPSW.StairBand.bounds
#check @BPSW.StairBand.separated
#print axioms BPSW.StairBand.bounds
#print axioms BPSW.StairBand.separated
