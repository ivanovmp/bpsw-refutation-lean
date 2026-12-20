import BPSW.StairScale

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open Filter

namespace BPSW.BandGrid


def g (K b : ℕ) := Nat.log 2 b / (100*(K+1))
def a (K b i : ℕ) := Nat.log 2 b / 10 + (2*i+1)*g K b
def lo (K b i : ℕ) := 2 ^ a K b i
def hi (K b i : ℕ) := 2 ^ (a K b i + g K b)

variable {K b i j : ℕ}

theorem limits (hb : 0 < b) (hg : 1 ≤ g K b) (hi' : i ≤ K) :
    b < (lo K b i)^10 ∧ (hi K b i)^8 ≤ b ∧ lo K b i < hi K b i := by
  let l := Nat.log 2 b
  have hh : 50*((2*i+2)*g K b) ≤ l := by
    calc
      _ = g K b * (100*(i+1)) := by ring
      _ ≤ g K b * (100*(K+1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ l := Nat.div_mul_le_self _ _
  have h0 : 1 ≤ (2*i+1)*g K b := Nat.mul_pos (by omega) hg
  have h1 : l+1 ≤ a K b i*10 := by unfold a; omega
  have h2 : (a K b i + g K b)*8 ≤ l := by
    rw [show 2*i+2 = 2*i+1+1 by omega,add_mul,one_mul] at hh
    unfold a
    omega
  unfold lo hi
  rw [← pow_mul,← pow_mul]
  exact ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).trans_le
    (Nat.pow_le_pow_right (by decide) h1),
    (Nat.pow_le_pow_right (by decide : 0 < 2) h2).trans (Nat.pow_log_le_self _ hb.ne'),
    Nat.pow_lt_pow_right (by decide) (by omega)⟩

theorem step (K b i : ℕ) : hi K b i = 2^g K b * lo K b i := by
  rw [hi,lo,add_comm,pow_add]

theorem gap (hij : i < j) : 2^g K b * hi K b i ≤ lo K b j := by
  have he := Nat.mul_le_mul_right (g K b) (show 2*i+1+2 ≤ 2*j+1 by omega)
  rw [add_mul,two_mul (g K b)] at he
  rw [hi,lo,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

theorem grows (K t : ℕ) : ∀ᶠ b : ℕ in atTop, t ≤ g K b := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(t*(100*(K+1))))] with b hb
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 100*(K+1))).mpr (Nat.le_log_of_pow_le (by decide) hb)

end BPSW.BandGrid

#check @BPSW.BandGrid.limits
#check @BPSW.BandGrid.step
#check @BPSW.BandGrid.gap
#check @BPSW.BandGrid.grows
#print axioms BPSW.BandGrid.limits
#print axioms BPSW.BandGrid.step
#print axioms BPSW.BandGrid.gap
#print axioms BPSW.BandGrid.grows
