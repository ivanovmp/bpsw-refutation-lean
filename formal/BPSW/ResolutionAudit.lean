import BPSW.Resolution

/- Check the exact types again in an importing file, with no open namespaces. -/

example : ∃ n m : Nat, 1 < m ∧ m < n ∧ m ∣ n ∧ ¬ Nat.Prime n ∧
    BPSW.bpswSS n = true ∧ BPSW.bpswWW n = true ∧
    BPSW.bpswSW n = true ∧ BPSW.bpswWS n = true :=
  BPSW.Resolution.common_composite

example : ¬ (∀ n : Nat, BPSW.bpswSS n = true ↔ Nat.Prime n) :=
  BPSW.Resolution.not_correct_ss

example : ¬ (∀ n : Nat, BPSW.bpswWW n = true ↔ Nat.Prime n) :=
  BPSW.Resolution.not_correct_ww

example : ¬ (∀ n : Nat, BPSW.bpswSW n = true ↔ Nat.Prime n) :=
  BPSW.Resolution.not_correct_sw

example : ¬ (∀ n : Nat, BPSW.bpswWS n = true ↔ Nat.Prime n) :=
  BPSW.Resolution.not_correct_ws

#check @BPSW.GramFinish.gram
#print axioms BPSW.GramFinish.gram
#check @BPSW.CutoffFiber.Local.weaken
#print axioms BPSW.CutoffFiber.Local.weaken
#check @BPSW.bpswSS_spec
#print axioms BPSW.bpswSS_spec
#check @BPSW.bpswWW_spec
#print axioms BPSW.bpswWW_spec
#check @BPSW.bpswSW_spec
#print axioms BPSW.bpswSW_spec
#check @BPSW.bpswWS_spec
#print axioms BPSW.bpswWS_spec
#check @BPSW.Resolution.not_correct_ss
#print axioms BPSW.Resolution.not_correct_ss
#check @BPSW.Resolution.common_composite
#print axioms BPSW.Resolution.common_composite
#check @BPSW.Resolution.not_correct_ww
#print axioms BPSW.Resolution.not_correct_ww
#check @BPSW.Resolution.not_correct_sw
#print axioms BPSW.Resolution.not_correct_sw
#check @BPSW.Resolution.not_correct_ws
#print axioms BPSW.Resolution.not_correct_ws
