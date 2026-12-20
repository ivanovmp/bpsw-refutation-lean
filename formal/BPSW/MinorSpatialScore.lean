import BPSW.MinorAngleTest
import BPSW.MinorMidpoint
import BPSW.MinorAxes

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSpatialScore


open BPSW.MinorScore BPSW.MinorLine BPSW.MinorMidpoint BPSW.MinorCase
open BPSW.MinorPower BPSW.MinorArray BPSW.MinorAngleTest BPSW.MinorHull

private theorem lower (z : Vec) (x a : ℝ) : Cuts (fun r => a ≤ x*tau z r) 1 := by
  refine MinorScore.change (MinorProbeCuts.le a 0 (x*z.1) (x*z.2)) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

private theorem upper (z : Vec) (x a : ℝ) : Cuts (fun r => x*tau z r ≤ a) 1 := by
  refine MinorScore.change (MinorProbeCuts.le (x*z.1) (x*z.2) a 0) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

private theorem strict (z : Vec) (x a : ℝ) : Cuts (fun r => a < x*tau z r) 1 := by
  refine MinorScore.change (MinorProbeCuts.lt a 0 (x*z.1) (x*z.2)) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

theorem six (h f : ℕ) (z : Vec) (x y : ℝ) : Cuts (spatial h f z x y) 6 := by
  have hc := both (lower z x 1) (both (upper z x 16) (both (strict z y 1)
    (both (upper z y 2) (both (strict z (h*x) f) (upper z (h*x) (2*f))))))
  refine MinorScore.change hc fun r => ?_
  simp only [spatial,mul_assoc]

def allTests (d : Data) (W : Finset (Site d)) (x y r : ℝ) :=
  ∀ a ∈ W, spatial (H d) (total a.1) a.2 x y r ∧ testAt d a r

theorem short (d : Data) (W : Finset (Site d)) (x r : ℝ) :
    interval (fun y => allTests d W x y r) := by
  intro a b c hab hbc ha hc p hp
  obtain ⟨⟨hl,hu,h1,h2,h3,h4⟩,ht⟩ := ha p hp
  obtain ⟨⟨_,_,h1',h2',_⟩,_⟩ := hc p hp
  refine ⟨⟨hl,hu,?_,?_,h3,h4⟩,ht⟩
  · rcases le_total 0 (tau p.2 r) with h|h
    · exact h1.trans_le (mul_le_mul_of_nonneg_right hab h)
    · exact h1'.trans_le (mul_le_mul_of_nonpos_right hbc h)
  · rcases le_total 0 (tau p.2 r) with h|h
    · exact (mul_le_mul_of_nonneg_right hbc h).trans h2'
    · exact (mul_le_mul_of_nonpos_right hab h).trans h2

def K (d : Data) := 2^(4*n d.b+5)

theorem cuts (d : Data) (W : Finset (Site d)) (hw : W.card ≤ 2*n d.b) (x y : ℝ) :
    Cuts (allTests d W x y) (K d) := by
  have hh (a : Site d) (_ha : a ∈ W) :=
    both (six (H d) (total a.1) a.2 x y) (MinorAngleTest.cuts d a)
  refine MinorScore.weaken (MinorScore.all_on (S:=W)
    (A:=fun a r => spatial (H d) (total a.1) a.2 x y r ∧ testAt d a r)
    (k:=fun _ => 6+2^(3*n d.b+4)) hh) ?_
  rw [Finset.sum_const,smul_eq_mul]
  have ha : 2*n d.b ≤ 2^n d.b := by
    have hn := (MinorBudget.base d.hb).1
    have h := Nat.lt_two_pow_self (n:=n d.b - 1)
    have eq : 2^n d.b = 2 * 2^(n d.b-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n d.b)]
    rw [eq]
    omega
  have hb : 6 ≤ (2:ℕ)^(3*n d.b+4) :=
    le_trans (by decide : 6 ≤ 2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  refine le_trans (Nat.mul_le_mul (hw.trans ha) (Nat.add_le_add_right hb _)) ?_
  rw [← two_mul,← pow_succ',← pow_add,K]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.MinorSpatialScore

#check @BPSW.MinorSpatialScore.six
#check @BPSW.MinorSpatialScore.short
#check @BPSW.MinorSpatialScore.cuts
#print axioms BPSW.MinorSpatialScore.six
#print axioms BPSW.MinorSpatialScore.short
#print axioms BPSW.MinorSpatialScore.cuts
