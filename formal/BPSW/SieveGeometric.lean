import BPSW.SieveBands
import BPSW.SieveBandCap

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveBands

namespace BPSW.SieveGeometric

variable {b D Z x Y J n F N : ℕ} {L : ℝ}

theorem covers (hf : 0 < F) (hn : F < n) (hu : n ≤ F^(2*J)) :
    ∃ j ∈ Finset.Ioc 0 J, F^j ≤ n ∧ n ≤ F^(2*j) := by
  induction J with
  | zero =>
    simp only [mul_zero,pow_zero] at hu
    omega
  | succ J ih =>
    by_cases h : n ≤ F^(2*J)
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      rw [Finset.mem_Ioc] at hj
      exact ⟨j,Finset.mem_Ioc.mpr ⟨hj.1,by omega⟩,h1,h2⟩
    refine ⟨J+1,Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩,?_,hu⟩
    rcases Nat.eq_zero_or_pos J with rfl|hj
    · simpa using hn.le
    exact (Nat.pow_le_pow_right hf (by omega : J+1 ≤ 2*J)).trans (by omega)

def bands (hF : 0 < F) (hx : F^6 ≤ x) (hN : N ≤ F^(2*J)) : Cover x F N where
  J := Finset.Ioc 0 J
  R j := F^j
  Q j := F^(2*j)
  pos _ _ := by positivity
  size j _ := by
    rw [← pow_mul,show 2*j*3 = 6*j by omega,pow_mul]
    exact Nat.pow_le_pow_left hx _
  covers _ h h' := covers hF h (h'.trans hN)

theorem bound (hb : 3 ≤ b) (hy : 0 < Y) (hl : 0 ≤ L) (hu : L ≤ b)
    (hx : x ≤ b*Y) (hd : D ≤ b) (hz : Z ≤ b) (hf : J.factorial ≤ b)
    (hF : (b^100)^6 ≤ x) (hN : N ≤ (b^100)^(2*J)) :
    ∃ c : Cover x (b^100) N,
      high c D Z Y L (1/(b:ℝ)^2) ≤ (J:ℝ)/b := by
  have hp : 0 < b := by omega
  refine ⟨bands (by positivity) hF hN,?_⟩
  change (∑ j ∈ Finset.Ioc 0 J,
    SieveWindow.cap D Z Y x j ((b^100)^j) L (1/(b:ℝ)^2)) ≤ _
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc 0 J, 1/(b:ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨h0,h1⟩ := Finset.mem_Ioc.mp hj
      exact SieveBandCap.bound hb hy hl hu hx hd hz h0 ((Nat.factorial_le h1).trans hf)
    _ = _ := by rw [Finset.sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]; ring

end BPSW.SieveGeometric

#check @BPSW.SieveGeometric.covers
#check @BPSW.SieveGeometric.bound
#print axioms BPSW.SieveGeometric.covers
#print axioms BPSW.SieveGeometric.bound
