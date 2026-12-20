import BPSW.BandGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open Filter

namespace BPSW.BandSize


open BPSW.BandGrid
variable {K b i j C : ℕ}

private theorem square (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.mul_le_mul_right n hn
    rw [pow_succ 2 n]
    nlinarith only [ih,h,hn]

theorem lower (hg : 10*C+4 ≤ g K b) (i : ℕ) :
    C * (Nat.log 2 b+1) ≤ lo K b i ∧ b^C ≤ 2^lo K b i := by
  have hh : g K b ≤ (2*i+1)*g K b := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 10*C ≤ a K b i := by unfold a; omega
  have hl : Nat.log 2 b+1 ≤ 10*a K b i := by unfold a; omega
  have he : C * (Nat.log 2 b+1) ≤ lo K b i := calc
    _ ≤ C * (10*a K b i) := Nat.mul_le_mul_left _ hl
    _ = (10*C)*a K b i := by ring
    _ ≤ (a K b i)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hc
    _ ≤ _ := square _ (by unfold a; omega)
  refine ⟨he, (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le C).trans ?_⟩
  rw [← pow_mul,mul_comm (Nat.log 2 b+1)]
  exact Nat.pow_le_pow_right (by decide) he

theorem upper (hb : 0 < b) (hg : K+3 ≤ g K b) (hi' : i ≤ K) :
    (3+K*hi K b i)^4 ≤ b := by
  have hh := (limits hb (by omega : 1 ≤ g K b) hi').2.1
  have h0 : K+3 ≤ hi K b i := hg.trans ((Nat.le_add_left _ (a K b i)).trans Nat.lt_two_pow_self.le)
  have he : 3 + K*hi K b i ≤ (hi K b i)^2 := by
    have hu := Nat.mul_le_mul_right (hi K b i) h0
    rw [pow_two]
    rw [add_mul] at hu
    omega
  refine (Nat.pow_le_pow_left he 4).trans ?_
  rw [← pow_mul]
  exact hh

theorem separated (hg : 1 ≤ g K b) (hij : i < j) : hi K b i < lo K b j := by
  have h : 0 < hi K b i := Nat.pow_pos (by decide)
  have he : 1 < (2:ℕ)^g K b := Nat.one_lt_two_pow (by omega)
  exact lt_of_lt_of_le (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right he h)
    (gap hij)

end BPSW.BandSize

#check @BPSW.BandSize.lower
#check @BPSW.BandSize.upper
#check @BPSW.BandSize.separated
#print axioms BPSW.BandSize.lower
#print axioms BPSW.BandSize.upper
#print axioms BPSW.BandSize.separated
