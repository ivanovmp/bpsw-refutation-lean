import BPSW.MomentMass
import BPSW.MomentGoal

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentRoot


open BPSW.MomentGrid BPSW.MomentMass
variable {k r : ℕ}

def m (k : ℕ) := (k^2+1)*k

def Estimate : Prop := ∀ k r : ℕ, 2^20 ≤ k → r < 2^k →
    2^(r*K k) * H (fun _ : Grid k r => 1) (m k) (2^r) 1 1 (k+1) ≤
    2^(k^9 + r*(2*m k)) * mass (fun _ : Grid k r => 1) (m k) (2^r) 1 1

theorem small (hk : 2^20 ≤ k) : m k < 2^(2*k) := by
  have aux (n : ℕ) (hn : 16 ≤ n) : n^3 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_right (n^2) hn,Nat.mul_le_mul_right n hn]
  have h := aux k (by omega)
  have he : (2:ℕ)^(k+1) ≤ 2^(2*k) := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at he
  unfold m
  nlinarith [Nat.mul_le_mul_right k (show 2 ≤ k^2 by nlinarith)]

theorem budget (hk : 2^20 ≤ k) : k^9 + 2*k*k + (k+1)*(2*m k) ≤ k^10 := by
  have h : 1 ≤ k := by omega
  have p (d : ℕ) (hd : d ≤ 9) := pow_le_pow_right₀ h hd
  unfold m
  nlinarith [p 1 (by decide),p 2 (by decide),p 3 (by decide),p 4 (by decide),
    Nat.mul_le_mul_right (k^9) (show 16 ≤ k by omega)]

theorem lower (b : ℕ) :
    (MomentGoal.high k r).card * ((2:ℝ)^r / 2^(k+1))^(2*b) ≤
    H (fun _ : Grid k r => 1) b (2^r) 1 1 (k+1) := by
  simp only [H,F_top,Nat.cast_pow,Nat.cast_ofNat,one_mul,← Finset.sum_filter]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx =>
    pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hx).2 _

theorem reduce (he : Estimate) : MomentGoal.Bound := by
  intro k r hk hr
  have h := (mul_le_mul_of_nonneg_left (lower (k:=k) (r:=r) (m k))
    (show (0:ℝ) ≤ 2^(r*K k) by positivity)).trans (he k r hk hr)
  have hu := h.trans (mul_le_mul_of_nonneg_left (mass_top (small hk)) (by positivity))
  rw [card] at hu
  push_cast at hu
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  have hs : ((MomentGoal.high k r).card:ℝ) ≤ (2:ℝ)^(k^10) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(r*K k + r*(2*m k)) by positivity)
    calc
      _ = 2^(r*K k) * ((MomentGoal.high k r).card * ((2:ℝ)^r)^(2*m k)) := by
        rw [pow_add,← pow_mul]
        ring
      _ ≤ _ := hu
      _ = 2^(k^9 + 2*k*k + (k+1)*(2*m k)) * (2:ℝ)^(r*K k + r*(2*m k)) := by
        simp only [← pow_mul,← pow_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (budget hk))
        (by positivity)
  exact_mod_cast hs

theorem not_correct_ss (he : Estimate) (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MomentGoal.not_correct_ss (reduce he) hm

end BPSW.MomentRoot

#check @BPSW.MomentRoot.small
#check @BPSW.MomentRoot.budget
#check @BPSW.MomentRoot.lower
#check @BPSW.MomentRoot.reduce
#check @BPSW.MomentRoot.not_correct_ss
#print axioms BPSW.MomentRoot.small
#print axioms BPSW.MomentRoot.budget
#print axioms BPSW.MomentRoot.lower
#print axioms BPSW.MomentRoot.reduce
#print axioms BPSW.MomentRoot.not_correct_ss
