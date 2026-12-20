import BPSW.Resolution

/- Audit of the public resolution and of the literal algorithm.
   Fully qualified names and explicit @-application rule out hidden
   parameters in the five final roots. -/
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Review1066

theorem ss :
    ¬ (∀ n : Nat, _root_.BPSW.bpswSS n = Bool.true ↔ _root_.Nat.Prime n) :=
  @_root_.BPSW.Resolution.not_correct_ss

theorem ww :
    ¬ (∀ n : Nat, _root_.BPSW.bpswWW n = Bool.true ↔ _root_.Nat.Prime n) :=
  @_root_.BPSW.Resolution.not_correct_ww

theorem ws :
    ¬ (∀ n : Nat, _root_.BPSW.bpswWS n = Bool.true ↔ _root_.Nat.Prime n) :=
  @_root_.BPSW.Resolution.not_correct_ws

theorem sw :
    ¬ (∀ n : Nat, _root_.BPSW.bpswSW n = Bool.true ↔ _root_.Nat.Prime n) :=
  @_root_.BPSW.Resolution.not_correct_sw

theorem joint :
    ∃ n m : Nat, 1 < m ∧ m < n ∧ m ∣ n ∧ ¬ _root_.Nat.Prime n ∧
      _root_.BPSW.bpswSS n = Bool.true ∧ _root_.BPSW.bpswWW n = Bool.true ∧
      _root_.BPSW.bpswSW n = Bool.true ∧ _root_.BPSW.bpswWS n = Bool.true :=
  @_root_.BPSW.Resolution.common_composite

theorem prime_meaning (n : Nat) :
    _root_.Nat.Prime n ↔ 2 ≤ n ∧ ∀ m : Nat, m ∣ n → m = 1 ∨ m = n := by
  constructor
  · exact fun hp => ⟨hp.two_le, fun m hm => hp.eq_one_or_self_of_dvd m hm⟩
  · rintro ⟨hn, h⟩
    by_contra hnp
    obtain ⟨m, hm, hm1, hmn⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
    rcases h m hm with h1 | h2 <;> omega

theorem lucas_values (n m : Nat) (p q : ZMod n) :
    BPSW.lucasU p q 0 = 0 ∧ BPSW.lucasU p q 1 = 1 ∧
    BPSW.lucasV p q 0 = 2 ∧ BPSW.lucasV p q 1 = p ∧
    BPSW.lucasU p q (m+2) = p*BPSW.lucasU p q (m+1) - q*BPSW.lucasU p q m ∧
    BPSW.lucasV p q (m+2) = p*BPSW.lucasV p q (m+1) - q*BPSW.lucasV p q m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem literal_ss (n : Nat) :
    let D (k : Nat) : Int := (-1 : Int)^k * ((2*k+5 : Nat) : Int)
    let Q (k : Nat) : Int := (1 - D k) / 4
    BPSW.bpswSS n = Bool.true ↔
      n = 2 ∨ ∃ k : Nat,
        (3 ≤ n ∧ Odd n ∧ (∀ a : Nat, n ≠ a^2) ∧
          ((jacobiSym (D k) n = -1 ∧ ∀ j < k, jacobiSym (D j) n ≠ -1) ∧
            ∀ j ≤ k, ¬ (1 < Nat.gcd (D j).natAbs n ∧ Nat.gcd (D j).natAbs n < n)) ∧
          Nat.gcd (Q k).natAbs n = 1) ∧
        (∃ s d : Nat, n-1 = 2^s*d ∧ Odd d ∧
          ((2 : ZMod n)^d = 1 ∨ ∃ r : Nat, r < s ∧ (2 : ZMod n)^(2^r*d) = -1)) ∧
        (∃ t e : Nat, n+1 = 2^t*e ∧ Odd e ∧
          (BPSW.lucasU (1 : ZMod n) (Q k : ZMod n) e = 0 ∨
            ∃ r : Nat, r < t ∧ BPSW.lucasV (1 : ZMod n) (Q k : ZMod n) (2^r*e) = 0)) :=
  BPSW.bpswSS_spec n

theorem literal_stop (n k : Nat) :
    BPSW.boundedFirstStop n = some k ↔
      BPSW.StopAt n k ∧ k < 2*n ∧ ∀ j < k, ¬ BPSW.StopAt n j :=
  BPSW.boundedFirstStop_eq_some_iff

theorem no_cutoff (n k : Nat) (hl : 3 ≤ n) (ho : Odd n)
    (hn : ∀ a : Nat, n ≠ a^2) :
    BPSW.Selected n k ↔ (BPSW.boundedFirstStop n = some k ∧
      ¬ (1 < Nat.gcd (BPSW.selfridgeD k).natAbs n ∧ Nat.gcd (BPSW.selfridgeD k).natAbs n < n)) :=
  BPSW.selected_iff_boundedFirstStop hl ho (by simpa using hn 3)

theorem primes (p : Nat) (hp : Nat.Prime p) :
    BPSW.bpswSS p = true ∧ BPSW.bpswWW p = true ∧
    BPSW.bpswSW p = true ∧ BPSW.bpswWS p = true :=
  ⟨BPSW.bpswSS_accepts_prime hp, BPSW.bpswWW_accepts_prime hp,
    BPSW.bpswSW_accepts_prime hp, BPSW.bpswWS_accepts_prime hp⟩

end Review1066

#print Nat.Prime
#print jacobiSym
#print ZMod
#print BPSW.bpswSS
#print BPSW.bpswWW
#print BPSW.bpswSW
#print BPSW.bpswWS
#print BPSW.guardedBool
#print BPSW.StopAt
#print BPSW.boundedFirstStop
#print BPSW.selectedStopGuardsBool
#print BPSW.strongMR2Bool
#print BPSW.strongLucasBool
#print BPSW.fermat2Bool
#print BPSW.ordinaryLucasBool
#print BPSW.Resolution.not_correct_ss
#check @BPSW.Resolution.common_composite
#check @BPSW.Resolution.not_correct_ww
#check @BPSW.Resolution.not_correct_ws
#check @BPSW.Resolution.not_correct_sw
#print axioms BPSW.Resolution.not_correct_ss
#print axioms BPSW.Resolution.common_composite
#print axioms BPSW.Resolution.not_correct_ww
#print axioms BPSW.Resolution.not_correct_ws
#print axioms BPSW.Resolution.not_correct_sw
#print axioms BPSW.MinorRowsClosure.not_correct_ss
#print axioms BPSW.GramFinish.gram
#print axioms BPSW.bpswSS_incorrect_iff_counterexample
#print axioms BPSW.strongMR2Bool_spec
#print axioms BPSW.strongLucasBool_spec
#print axioms BPSW.bpswSS_spec
#print axioms BPSW.bpswWW_spec
#print axioms BPSW.bpswSW_spec
#print axioms BPSW.bpswWS_spec
#print axioms BPSW.selected_unique
#print axioms BPSW.selfridge_discriminant
#print axioms BPSW.boundedFirstStop_ne_none
#print axioms BPSW.NegFifteenFullNeighbours.inputGuards_of_residues
#print axioms Review1066.ss
#print axioms Review1066.ww
#print axioms Review1066.ws
#print axioms Review1066.sw
#print axioms Review1066.joint
#print axioms Review1066.prime_meaning
#print axioms Review1066.lucas_values
#print axioms Review1066.literal_ss
#print axioms Review1066.literal_stop
#print axioms Review1066.no_cutoff
#print axioms Review1066.primes
