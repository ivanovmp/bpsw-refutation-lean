import BPSW.CutoffGood

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeInput BPSW.CutoffGood

namespace BPSW.CutoffOrder

variable {J Z X A r i : ℕ} {s : Menu J} {k : Fin J}

theorem point (h : good s A Z X k i) (hr : r ∈ large Z X i) :
    (Nat.gcd (r-1) (s.E k))^A ≤ 2^(s.n k) := by
  have he := Nat.pos_of_dvd_of_pos (s.dvd k) (NeZero.pos s.L)
  have hp : 0 < ∏ q ∈ large Z X i, Nat.gcd (q-1) (s.E k) :=
    Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_right _ he
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hp
    (Finset.dvd_prod_of_mem (fun q => Nat.gcd (q-1) (s.E k)) hr)) A).trans h

theorem two (ha : 2 ≤ A) (h : Nat.gcd (r-1) (s.E k)^A ≤ 2^(s.n k)) :
    2^(r-1).factorization 2 ∣ s.E k := by
  have hn := s.pos k
  have ht := s.small k (2^(s.n k)) (by positivity) le_rfl
  by_cases hh : (r-1).factorization 2 ≤ s.n k
  · exact (pow_dvd_pow _ hh).trans ht
  have hd := (pow_dvd_pow 2 (le_of_not_ge hh)).trans (Nat.ordProj_dvd (r-1) 2)
  have hp : 0 < Nat.gcd (r-1) (s.E k) := Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_dvd_of_pos (s.dvd k) (NeZero.pos s.L))
  have hl := (Nat.pow_le_pow_left (Nat.le_of_dvd hp (Nat.dvd_gcd hd ht)) A).trans h
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hl
  have := Nat.mul_le_mul_left (s.n k) ha
  omega

theorem cap (ha : 2 ≤ A) (h : Nat.gcd (r-1) (s.E k)^A ≤ 2^(s.n k)) :
    Nat.gcd (r-1) (s.E k) ≤ 2^(s.n k / A + 1) := by
  apply le_of_not_gt
  intro hh
  have hu := (Nat.pow_lt_pow_left hh (by omega : A ≠ 0)).trans_le h
  rw [← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hu
  exact (not_le.mpr hu) (by
    rw [add_mul,one_mul,mul_comm (s.n k / A)]
    have := Nat.div_add_mod (s.n k) A
    have := Nat.mod_lt (s.n k) (by omega : 0 < A)
    omega)

end BPSW.CutoffOrder

#check @BPSW.CutoffOrder.point
#check @BPSW.CutoffOrder.two
#check @BPSW.CutoffOrder.cap
#print axioms BPSW.CutoffOrder.point
#print axioms BPSW.CutoffOrder.two
#print axioms BPSW.CutoffOrder.cap
