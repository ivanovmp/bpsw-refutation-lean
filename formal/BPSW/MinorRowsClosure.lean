import BPSW.MinorSharpFill
import BPSW.MinorAverageFill
import BPSW.MinorPlain
import BPSW.MinorPositiveClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRowsClosure


open MinorCase MinorMidpoint MinorPositiveClosure MinorTwoForms

theorem counts {d : Data} {t : Point} (ht : t ∈ grid (res d)) : Counts d t :=
  ⟨MinorPlain.sharp_bound d t,MinorPlain.rough_bound d t,
    MinorSharpFill.sharp_bound ht,MinorAverageFill.rough_bound d t⟩

theorem rows (d : Data) : Rows d :=
  MinorPositiveClosure.rows fun _ ht => counts ht

theorem not_correct_ss (hg : ∀ d, Gram d) : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorTwoForms.not_correct_ss rows hg

end BPSW.MinorRowsClosure

#check @BPSW.MinorRowsClosure.counts
#check @BPSW.MinorRowsClosure.rows
#check @BPSW.MinorRowsClosure.not_correct_ss
#print axioms BPSW.MinorRowsClosure.counts
#print axioms BPSW.MinorRowsClosure.rows
#print axioms BPSW.MinorRowsClosure.not_correct_ss
