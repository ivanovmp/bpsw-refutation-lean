import BPSW.RareExponent
import Mathlib.Tactic.NormNum

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.RareSmall

def C (K : ℕ) : ℕ := 1004 + K*(1+(Nat.log 2 K+1))

private theorem exponent_bound {b y K : ℕ} (hJ : 0 < b/(y+1))
    (hr : b%(y+1) ≤ b/(y+1)) :
    RareExponent.E b y K ≤ C K*(Nat.log 2 b+1)*(b/(y+1)) := by
  let lam := Nat.log 2 b+1
  let kap := Nat.log 2 K+1
  let J := b/(y+1)
  have hlam : 0 < lam := Nat.succ_pos _
  have hbase : 9+289*lam ≤ 298*lam*J :=
    (show 9+289*lam ≤ 298*lam by omega).trans (Nat.le_mul_of_pos_right _ hJ)
  have hkap : kap ≤ kap*lam := Nat.le_mul_of_pos_right _ hlam
  have hco : K*(lam+kap) ≤ (K*(1+kap))*lam := calc
    _ ≤ K*(lam + kap*lam) := Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hkap)
    _ = _ := by ring
  have hh : 704*lam + K*(lam+kap) + 1 ≤ 704*lam + (K*(1+kap))*lam + lam :=
    Nat.add_le_add (Nat.add_le_add le_rfl hco) hlam
  have hr' : b%(y+1) ≤ lam*J := hr.trans (Nat.le_mul_of_pos_left _ hlam)
  change 9+289*lam+(704*lam+K*(lam+kap)+1)*J+b%(y+1) ≤
    (1004+K*(1+kap))*lam*J
  calc
    _ ≤ 298*lam*J+(704*lam+(K*(1+kap))*lam+lam)*J+lam*J :=
      Nat.add_le_add (Nat.add_le_add hbase (Nat.mul_le_mul_right J hh)) hr'
    _ = _ := by ring

theorem bound {b y K : ℕ} (hb : 32 ≤ b) (hby : b ≤ y^10) (hyb : y^4 ≤ b)
    (hC : (C K*(Nat.log 2 b+1))^20 ≤ b) : (RareExponent.E b y K)^20 ≤ b^19 := by
  let J := b/(y+1)
  let lam := Nat.log 2 b+1
  have hy : 2 ≤ y := by
    by_contra hn
    have ht := Nat.pow_le_pow_left (show y ≤ 1 by omega) 10
    have hbad : 32 ≤ (1:ℕ)^10 := hb.trans (hby.trans ht)
    norm_num at hbad
  have hy₀ : 0 < y := by omega
  have hJprod : J*(y+1) ≤ b := Nat.div_mul_le_self _ _
  have hycube : y+1 ≤ y^3 := calc
    _ ≤ 2*y := by omega
    _ ≤ y^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hy
    _ ≤ _ := Nat.pow_le_pow_right hy₀ (by decide)
  have hyJ : y ≤ J := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr
    calc
      _ ≤ y*y^3 := Nat.mul_le_mul_left y hycube
      _ = y^4 := (pow_succ' y 3).symm
      _ ≤ _ := hyb
  have hJ₀ : 0 < J := hy₀.trans_le hyJ
  have hmod : b%(y+1) ≤ J := (Nat.lt_succ_iff.mp (Nat.mod_lt b (Nat.succ_pos y))).trans hyJ
  have hmul : J*y ≤ b := (Nat.mul_le_mul_left J (Nat.le_succ y)).trans hJprod
  have htenth : J^10 ≤ b^9 := by
    have h : b*J^10 ≤ b*b^9 := calc
      _ ≤ y^10*J^10 := Nat.mul_le_mul_right _ hby
      _ = (J*y)^10 := by rw [mul_pow, mul_comm (J^10)]
      _ ≤ b^10 := Nat.pow_le_pow_left hmul _
      _ = b*b^9 := pow_succ' b 9
    exact Nat.le_of_mul_le_mul_left h (by omega)
  calc
    _ ≤ (C K*lam*J)^20 := Nat.pow_le_pow_left (exponent_bound hJ₀ hmod) _
    _ = (C K*lam)^20*(J^10)^2 := by rw [mul_pow, ← pow_mul]
    _ ≤ b*(b^9)^2 := Nat.mul_le_mul hC (Nat.pow_le_pow_left htenth _)
    _ = _ := by rw [← pow_mul]; exact (pow_succ' b 18).symm

end BPSW.RareSmall

#check @BPSW.RareSmall.C
#check @BPSW.RareSmall.bound
#print axioms BPSW.RareSmall.bound