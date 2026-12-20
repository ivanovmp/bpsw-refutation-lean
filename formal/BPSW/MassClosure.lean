import BPSW.MassTarget
import BPSW.JointClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassData BPSW.MassTarget

namespace BPSW.MassClosure


def Supply := ∀ᶠ s : ℕ in atTop, ∃ r p : ℕ, MassFee.Choice (K s) r p ∧
  ∃ᶠ m : ℕ in atTop, Correlation s r p m

theorem prime_mass (h : Supply) : BoxClosure.PrimeMass := by
  refine ⟨1/368640,by norm_num,?_⟩
  filter_upwards [h,eventually_ge_atTop 100] with s hh hs
  obtain ⟨r,p,c,hf⟩ := hh
  exact reduction hs c hf

theorem not_correct_ss (h : Supply) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  JointClosure.not_correct_ss (prime_mass h)

end BPSW.MassClosure

#check @BPSW.MassClosure.prime_mass
#check @BPSW.MassClosure.not_correct_ss
#print axioms BPSW.MassClosure.prime_mass
#print axioms BPSW.MassClosure.not_correct_ss
