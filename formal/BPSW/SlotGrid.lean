import BPSW.SlotSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassRamp BPSW.MassData BPSW.SlotSum

namespace BPSW.SlotGrid


variable {s r p n : ℕ}

theorem eventual (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hn : denom s r p ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, w ≤ 2^(m/step r p) → Grid s r p m n w := by
  let d := step r p
  have hp := c.pos
  have hd : 0 < d := by unfold d step; positivity
  have hk : 1 ≤ K s := by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have he : 2 ≤ denom s r p := by
    have hh : 4 ≤ 4*K s*d :=
      (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_mul_of_pos_right _ hd)
    exact le_trans (by decide) hh
  filter_upwards [MassReady.ready hs c,eventually_ge_atTop ((4*p+3)*d)] with m h hm
  intro w hw
  let u := m/d
  have hu : 4*p+3 ≤ u := (Nat.le_div_iff_mul_le hd).mpr hm
  have hu' : 1 ≤ u := by omega
  have hb : 2^u ≤ lo p u :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hp)
  refine ⟨by omega,he.trans hn,2^u,one_lt_pow₀ (by decide) (by omega),hw,?_,?_⟩
  · rw [← h.dyad,BoxDyadic.X,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hh : m < d*(u+1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self u)
    have hn' : 4*K s*d ≤ n := hn
    have hu'' : u+1 ≤ 4*u := by omega
    change K s*m ≤ u*n
    calc
      _ ≤ K s*(d*(4*u)) := Nat.mul_le_mul_left _ (hh.le.trans (Nat.mul_le_mul_left _ hu''))
      _ = u*(4*K s*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn'
  · intro i hi q hq hq'
    exact (MassRamp.both hs hp hu rfl hi h.dyad).1 q hq (hq'.trans hb)

end BPSW.SlotGrid

#check @BPSW.SlotGrid.eventual
#print axioms BPSW.SlotGrid.eventual
