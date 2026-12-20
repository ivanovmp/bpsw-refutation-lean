import BPSW.MassGap

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.ShortTail

namespace BPSW.MassFee


structure Choice (K r p : ℕ) : Prop where
  pos : 1 ≤ p
  even : Even r
  small : fee r ≤ 1/2
  cost : 8*(K:ℝ)*(↑(2*r+5:ℕ):ℝ)*(3*fee r+7056/p) ≤ 1/128

variable {K r p u m t n : ℕ}

theorem choose (hK : 1 ≤ K) : ∃ r p : ℕ, Choice K r p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (SieveDyadic.dominates (70000*K*Real.exp 216) 1)
  let r := 2*(N+1)
  let L := 2*r+5
  let p := 100000000*K*L
  have hr : 1 ≤ r := by unfold r; omega
  have hL : 1 ≤ L := by unfold L; omega
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 1 ≤ p := by unfold p; exact Nat.mul_pos (Nat.mul_pos (by decide) hK) hL
  have h : 10000*(K:ℝ)*L*fee r ≤ 1 := by
    rw [fee,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have hh := (hN r (by unfold r; omega)).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) r)
    rw [pow_one] at hh
    have hu : (L:ℝ) ≤ 7*r := by exact_mod_cast (show L ≤ 7*r by unfold L; omega)
    linarith only [hh,mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 10000*K*Real.exp 216)]
  have he : 0 ≤ fee r := by unfold fee; positivity
  have hf : 1 ≤ (K:ℝ)*L := one_le_mul_of_one_le_of_one_le hk hl
  refine ⟨r,p,hp,⟨N+1,two_mul _⟩,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hf he,h]
  · have hh : 8*(K:ℝ)*L*(7056/p) ≤ 1/256 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      unfold p
      push_cast
      linarith only [hf]
    change 8*(K:ℝ)*L*(3*fee r+7056/p) ≤ _
    linarith only [h,hh]

theorem main (c : Choice K r p) (hu : 1 ≤ u)
    (hm : m ≤ 2*(4*p*(2*r+5))*u) (ht : t = 2^(p*u)) (hn : 2*n = 2^(K*m)) :
    Real.log (↑(2*n:ℕ):ℝ) * (3 * fee r + (u:ℝ)*(3528 / Real.log t)) ≤
      Real.log t / 128 := by
  let L := 2*r+5
  have hp := c.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.log t = (p:ℝ)*u*Real.log 2 := by
    rw [ht,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hpos : 0 < Real.log t := by rw [he]; positivity
  have hh : (u:ℝ)*(3528 / Real.log t) ≤ 7056/p := by
    rw [← mul_div_assoc,div_le_div_iff₀ hpos (by positivity),he]
    linarith only [mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1
      (by positivity : 0 ≤ (p:ℝ)*u)]
  have hx : Real.log (↑(2*n:ℕ):ℝ) ≤ 8*(K:ℝ)*L*Real.log t := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,he]
    have h : (m:ℝ) ≤ 2*(4*(p:ℝ)*L)*u := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K*Real.log 2)]
  have hf : 0 ≤ fee r := by unfold fee; positivity
  refine le_trans (mul_le_mul hx (add_le_add le_rfl hh)
    (by positivity) (by positivity)) ?_
  have h : 8*(K:ℝ)*L*(3*fee r+7056/p) ≤ 1/128 := c.cost
  linarith only [mul_le_mul_of_nonneg_left h hpos.le]

end BPSW.MassFee

#check @BPSW.MassFee.choose
#check @BPSW.MassFee.main
#print axioms BPSW.MassFee.choose
#print axioms BPSW.MassFee.main
