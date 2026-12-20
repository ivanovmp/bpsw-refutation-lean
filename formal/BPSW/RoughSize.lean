import BPSW.OldGap
import BPSW.OldLateCard
import BPSW.MasterCrt
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.IntegralDomain

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.RoughSize

open MasterCrt OldProjection OldLateCard NegFifteenPhysical

theorem unit_card (r : ℕ) [NeZero r] : Fintype.card (ZMod r)ˣ ≤ r := by
  rw [ZMod.card_units_eq_totient]
  exact Nat.totient_le _

theorem ambient_card (d Q R : ℕ) [NeZero d] [NeZero Q] [NeZero R] :
    Fintype.card (V d Q R) ≤ d * (Q * R) := by
  unfold V
  rw [Fintype.card_prod, Fintype.card_prod]
  exact Nat.mul_le_mul (unit_card d) (Nat.mul_le_mul (unit_card Q) (unit_card R))

theorem late_card {R E k : ℕ} [NeZero R] (hs : Squarefree R)
    (hk : R.primeFactors.card ≤ k) (hE : 0 < E) :
    Fintype.card (lateGroup (ZMod R)ˣ E) ≤ E^k := by
  have hp : Primes R.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1
  letI : ∀ i : ↥R.primeFactors, Fact (Nat.Prime i.val) := fun i => ⟨hp i.val i.property⟩
  let e := (split hp).symm.trans (Units.mapEquiv
    (ZMod.ringEquivCongr (Nat.prod_primeFactors_of_squarefree hs)).toMulEquiv)
  refine (card_lateGroup_le (G := fun i : ↥R.primeFactors => (ZMod i.val)ˣ) e hE).trans ?_
  rw [Fintype.card_coe]
  exact Nat.pow_le_pow_right hE hk

end BPSW.RoughSize
#check @BPSW.RoughSize.unit_card
#print axioms BPSW.RoughSize.unit_card
#check @BPSW.RoughSize.ambient_card
#print axioms BPSW.RoughSize.ambient_card
#check @BPSW.RoughSize.late_card
#print axioms BPSW.RoughSize.late_card
