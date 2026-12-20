import BPSW.MinorSpatialScore
import BPSW.MinorPrimitiveRows
import BPSW.MinorVisitedPrimes

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRes


open BPSW.MinorMidpoint BPSW.MinorCase BPSW.MinorPower BPSW.MinorTarget
open BPSW.MinorPrimitiveRows BPSW.MinorVisitedPrimes
variable (d : Data)

theorem threshold : 2^n d.b < res d := by
  have hn := (MinorBudget.base d.hb).1
  unfold res
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

theorem square : (res d)^2 ≤ d.V := by
  refine le_trans ?_ d.box.short
  rw [res,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := d.sep; omega)

theorem long : res d*d.V ≤ U d := by
  have h : res d ≤ 2^(2*d.k) :=
    Nat.pow_le_pow_right (by decide) (by have := d.sep; omega)
  have hh := (Nat.mul_le_mul_right _ h).trans d.box.long
  exact hh.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem box : Z d ≤ res d := by
  have hn := (MinorBudget.base d.hb).1
  have hq := (MinorCase.len d).2
  have h : d.i + d.y ≤ n d.b := by
    have hi := d.dyad
    have hy := MinorMenu.band_size d.hf d.hy
    have hs := d.short
    rw [← MinorCase.size,mul_assoc,add_mul,one_mul] at hs
    omega
  have hh : H d ≤ 2^n d.b := by
    rw [H,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  have hq' : l d+1 ≤ 2^n d.b :=
    le_trans (by omega : l d+1 ≤ n d.b) (Nat.lt_two_pow_self).le
  change 8*(l d+1)*H d+2 ≤ _
  have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hq') hh
  have he : 8*2^n d.b*2^n d.b = 2^(3+n d.b+n d.b) := by
    rw [pow_add,pow_add]; rfl
  rw [he] at hu
  have ht : 2 ≤ (2:ℕ)^(3+n d.b+n d.b) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 3+n d.b+n d.b by omega)
  refine le_trans (Nat.add_le_add hu ht) ?_
  rw [← two_mul,← pow_succ',res]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem support_sub {W : Finset (Site d)}
    (hp : (∏ p ∈ support W,p) ≤ 2^((n d.b)^2)) : support W ⊆ allP d.V := by
  intro p h
  have ht (q) (hq : q ∈ support W) := MinorVisitedPrimes.prime d.hf hq
  have h1 := Nat.le_of_dvd (Finset.prod_pos fun q hq => (ht q hq).pos)
    (Finset.dvd_prod_of_mem (fun q => q) h)
  have h2 : 2^((n d.b)^2) ≤ d.V :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by have := d.sep; omega)).trans d.box.short
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(ht p h).one_le,(h1.trans (hp.trans h2)).trans (by omega)⟩,ht p h⟩

end BPSW.MinorRes

#check @BPSW.MinorRes.threshold
#check @BPSW.MinorRes.square
#check @BPSW.MinorRes.long
#check @BPSW.MinorRes.box
#check @BPSW.MinorRes.support_sub
#print axioms BPSW.MinorRes.threshold
#print axioms BPSW.MinorRes.square
#print axioms BPSW.MinorRes.long
#print axioms BPSW.MinorRes.box
#print axioms BPSW.MinorRes.support_sub
