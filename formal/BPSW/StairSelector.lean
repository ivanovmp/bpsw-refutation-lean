import BPSW.MassBox
import Mathlib.Data.Nat.GCD.BigOperators

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.StairSelector

noncomputable def G0 (s m z : ℕ) : ℝ :=
  MassBox.F s m (z+1) - MassBox.center s m

theorem selector_iff {a z : ℕ} (ha6 : a ≡ 1 [MOD 6]) (haD : a.Coprime 120120) :
    a*z ≡ 20020 [MOD 120120] ↔ z ≡ 20020 [MOD 120120] := by
  have hfix : a*20020 ≡ 20020 [MOD 120120] := by
    simpa only [one_mul, show 6*20020 = 120120 by decide] using ha6.mul_right' 20020
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime haD.symm (h.trans hfix.symm),
    fun h => (h.mul_left a).trans hfix⟩

private theorem shift_class (z : ℕ) :
    (z+1)%120120 = 20021 ↔ z ≡ 20020 [MOD 120120] := by
  have he : (z+1) ≡ (20020+1) [MOD 120120] ↔ z ≡ 20020 [MOD 120120] :=
    ⟨Nat.ModEq.add_right_cancel' 1, Nat.ModEq.add_right 1⟩
  simpa only [Nat.ModEq, show (20020+1)%120120 = 20021 by decide] using he

theorem weight_mul {S : Finset ℕ} {a z k : ℕ} (hS : ∀ q ∈ S, a.Coprime q) :
    BoxWeight.weight S k (a*z) = BoxWeight.weight S k z := by
  rw [BoxWeight.formula, BoxWeight.formula]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : a.Coprime (BoxWeight.base f) :=
    Nat.Coprime.prod_right fun i _ => hS _ (f i).property
  have hd : BoxWeight.base f ∣ a*z ↔ BoxWeight.base f ∣ z :=
    ⟨hc.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h a⟩
  simp only [hd]

theorem invariant {s m a z : ℕ} (ha6 : a ≡ 1 [MOD 6]) (haD : a.Coprime 120120)
    (hSlots : ∀ q ∈ BoxDyadic.choices s m, a.Coprime q) :
    G0 s m (a*z) = G0 s m z := by
  simp only [G0, MassBox.F, Nat.add_sub_cancel, shift_class, selector_iff ha6 haD,
    weight_mul hSlots]

end BPSW.StairSelector

#check @BPSW.StairSelector.selector_iff
#check @BPSW.StairSelector.weight_mul
#check @BPSW.StairSelector.invariant
#print axioms BPSW.StairSelector.selector_iff
#print axioms BPSW.StairSelector.weight_mul
#print axioms BPSW.StairSelector.invariant
