import BPSW.GramProgression

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramBuckets


open BPSW.GramProgression
variable {G d : ℕ} [NeZero G] {ξ : ZMod G}

def Separate (ξ : ZMod G) (d : ℕ) :=
  ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) → (G:ℤ) ≤ 2*(d:ℤ)*|h*(ξ.val:ℤ)-k*G|

def slot (d : ℕ) (ξ : ZMod G) (h : ℤ) :=
  (decide (0 ≤ rem ξ h), bin d ξ h)

theorem bin_le (d : ℕ) (ξ : ZMod G) (h : ℤ) : bin d ξ h ≤ d := by
  have hG := NeZero.pos G
  have hh : (rem ξ h).natAbs*2 ≤ G :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (ZMod.natAbs_valMinAbs_le _)
  rw [← Nat.lt_succ_iff,bin,Nat.div_lt_iff_lt_mul hG]
  rw [Nat.succ_mul d G]
  rw [show 2*d*(rem ξ h).natAbs = d*((rem ξ h).natAbs*2) by ring]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left d hh) (Nat.lt_add_of_pos_right hG)

private theorem limits (d : ℕ) (ξ : ZMod G) (h : ℤ) :
    (bin d ξ h:ℤ)*G ≤ 2*d*|rem ξ h| ∧ 2*d*|rem ξ h| < ((bin d ξ h:ℤ)+1)*G := by
  rw [← Int.natCast_natAbs]
  have h₁ : bin d ξ h * G ≤ 2*d*(rem ξ h).natAbs := Nat.div_mul_le_self _ _
  have h₂ : 2*d*(rem ξ h).natAbs < (bin d ξ h+1)*G :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos G)).mp (Nat.lt_succ_self _)
  exact_mod_cast And.intro h₁ h₂

theorem inj (hs : Separate ξ d) (E : Finset ℤ)
    (he : ∀ x ∈ E, ∀ y ∈ E, 2*|x-y| ≤ (d:ℤ)) :
    Set.InjOn (slot d ξ) E := by
  intro x hx y hy h
  obtain ⟨hsg,hj⟩ := Prod.mk.inj h
  change decide (0 ≤ rem ξ x) = decide (0 ≤ rem ξ y) at hsg
  change bin d ξ x = bin d ξ y at hj
  have hd : (G:ℤ) ∣ (x-y)*(ξ.val:ℤ) - (rem ξ x-rem ξ y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,rem,
      ZMod.coe_valMinAbs]
    ring
  obtain ⟨k,hk⟩ := hd
  by_contra hn
  have hsep := hs (x-y) k (sub_ne_zero.mpr hn) (he x hx y hy)
  rw [show (x-y)*(ξ.val:ℤ)-k*G = rem ξ x-rem ξ y by linear_combination hk] at hsep
  have hx' := limits d ξ x
  have hy' := limits d ξ y
  rw [hj] at hx'
  have hh : (0 ≤ rem ξ x ↔ 0 ≤ rem ξ y) := by simpa only [decide_eq_decide] using hsg
  suffices 2*(d:ℤ)*|rem ξ x-rem ξ y| < G from hsep.not_gt this
  rw [← abs_of_nonneg (show 0 ≤ 2*(d:ℤ) by positivity), ← abs_mul, abs_lt]
  by_cases hx0 : 0 ≤ rem ξ x
  · rw [abs_of_nonneg hx0] at hx'
    rw [abs_of_nonneg (hh.mp hx0)] at hy'
    constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [abs_of_neg (lt_of_not_ge hx0)] at hx'
    rw [abs_of_neg (lt_of_not_ge (mt hh.mpr hx0))] at hy'
    constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]

end BPSW.GramBuckets

#check @BPSW.GramBuckets.bin_le
#check @BPSW.GramBuckets.inj
#print axioms BPSW.GramBuckets.bin_le
#print axioms BPSW.GramBuckets.inj
