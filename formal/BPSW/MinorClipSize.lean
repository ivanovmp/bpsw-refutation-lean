import BPSW.MinorPlace

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorClipSize


theorem bound {H n q : ℕ} (hn : 32 ≤ n) (hq : n = 2*q) (hh : 1 ≤ H)
    (hp : H^2 ≤ 2^n) : (MinorPlace.clip (8*q*H+2)).card ≤ 2^(2*n) := by
  have aux (a : ℕ) (ha : 32 ≤ a) : (16*a)^2 ≤ (2:ℕ)^a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith : (16*(a+1))^2 ≤ (16*a)^2*2) (Nat.mul_le_mul_right 2 ih)
  let Z := 8*q*H+2
  have he : (Finset.Icc (-(Z:ℤ)) (Z:ℤ)).card = 2*Z+1 := by rw [Int.card_Icc]; omega
  have hs : 2*Z+1 ≤ (16*n)*H := by
    rw [hq]
    have hq' : 1 ≤ q := by omega
    have hpos : 1 ≤ q*H := Nat.mul_pos hq' hh
    unfold Z
    nlinarith
  change (MinorPlace.clip Z).card ≤ _
  rw [MinorPlace.clip,Finset.card_product,he,← sq,two_mul n,pow_add]
  refine (Nat.pow_le_pow_left hs 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul (aux n hn) hp

end BPSW.MinorClipSize

#check @BPSW.MinorClipSize.bound
#print axioms BPSW.MinorClipSize.bound
