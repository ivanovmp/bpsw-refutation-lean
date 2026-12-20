import BPSW.SlotSingle

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.BoxDyadic (bits)
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotCut


def index (s m : ℕ) := Nat.sqrt (Nat.sqrt (bits s m))
def W (s m : ℕ) := 2^index s m

variable {s : ℕ}

theorem root (s m a : ℕ) : a ≤ index s m ↔ a^4 ≤ bits s m := by
  rw [index,Nat.le_sqrt,Nat.le_sqrt]
  ring_nf

theorem lower (hs : 100 ≤ s) (a : ℕ) : ∀ᶠ m : ℕ in atTop, a ≤ W s m := by
  filter_upwards [eventually_ge_atTop (a^4)] with m hm
  have hs' : 0 < s := by omega
  have hh : a ≤ index s m := (root s m a).mpr
    (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  exact hh.trans Nat.lt_two_pow_self.le

theorem small (hs : 100 ≤ s) (L : ℕ) : ∀ᶠ m : ℕ in atTop, index s m * L ≤ m := by
  filter_upwards [eventually_ge_atTop ((K s*L+1)^4)] with m hm
  have hs' : 0 < s := by omega
  have ht : 0 < K s := by unfold K; positivity
  have hh : K s*L+1 ≤ index s m := (root s m _).mpr (hm.trans (Nat.le_mul_of_pos_left _ ht))
  have hl : 1 ≤ index s m := by omega
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = index s m * (K s*L) := by ring
    _ ≤ index s m * index s m := Nat.mul_le_mul_left _ (by omega)
    _ ≤ index s m ^ 4 := by
      rw [← sq]; exact Nat.pow_le_pow_right hl (by decide)
    _ ≤ _ := (root s m _).mp le_rfl

end BPSW.SlotCut

#check @BPSW.SlotCut.root
#check @BPSW.SlotCut.lower
#check @BPSW.SlotCut.small
#print axioms BPSW.SlotCut.root
#print axioms BPSW.SlotCut.lower
#print axioms BPSW.SlotCut.small
