import BPSW.Acceptances
import BPSW.SelectorTermination
import Mathlib.Data.Nat.Sqrt

/-!
Total executable reference implementations of WW/SW/WS/SS. The selector
uses its proved `2*n` bound; finite strong-component bounds are derived from
the original odd-part decomposition. No primality test occurs in a Bool
definition. These deliberately simple implementations prioritize exact
agreement with the relational specifications, not asymptotic performance.
-/

namespace BPSW

theorem oddPart_decomposition_bounds {m s d : ℕ}
    (hm : m = 2 ^ s * d) (hd : Odd d) : s ≤ m ∧ d ≤ m := by
  have hdpos : 0 < d := by
    obtain ⟨a, ha⟩ := hd
    omega
  have hp : 0 < (2 : ℕ) ^ s := pow_pos (by norm_num) s
  have hs : s < 2 ^ s := s.lt_two_pow_self
  constructor <;> rw [hm] <;> nlinarith

def fermat2Bool (n : ℕ) : Bool := decide ((2 : ZMod n) ^ (n - 1) = 1)

def ordinaryLucasBool (n : ℕ) (P Q : ZMod n) : Bool :=
  decide (lucasU P Q (n + 1) = 0)

def strongMR2Bool (n : ℕ) : Bool :=
  decide (∃ s : Fin (n - 1 + 1), ∃ d : Fin (n - 1 + 1),
    n - 1 = 2 ^ (s : ℕ) * (d : ℕ) ∧ Odd (d : ℕ) ∧
    ((2 : ZMod n) ^ (d : ℕ) = 1 ∨
      ∃ r : Fin (s : ℕ), (2 : ZMod n) ^ (2 ^ (r : ℕ) * (d : ℕ)) = -1))

def strongLucasBool (n : ℕ) (P Q : ZMod n) : Bool :=
  decide (∃ t : Fin (n + 1 + 1), ∃ e : Fin (n + 1 + 1),
    n + 1 = 2 ^ (t : ℕ) * (e : ℕ) ∧ Odd (e : ℕ) ∧
    (lucasU P Q (e : ℕ) = 0 ∨
      ∃ r : Fin (t : ℕ), lucasV P Q (2 ^ (r : ℕ) * (e : ℕ)) = 0))

theorem fermat2Bool_spec (n : ℕ) : fermat2Bool n = true ↔ Fermat2 n := by
  simp [fermat2Bool, Fermat2]

theorem ordinaryLucasBool_spec (n : ℕ) (P Q : ZMod n) :
    ordinaryLucasBool n P Q = true ↔ OrdinaryLucas n P Q := by
  simp [ordinaryLucasBool, OrdinaryLucas]

theorem strongMR2Bool_spec (n : ℕ) : strongMR2Bool n = true ↔ StrongMR2 n := by
  simp only [strongMR2Bool, decide_eq_true_eq]
  constructor
  · rintro ⟨s, d, hm, hd, hc⟩
    refine ⟨s, d, hm, hd, ?_⟩
    rcases hc with h | ⟨r, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, r.isLt, hr⟩
  · rintro ⟨s, d, hm, hd, hc⟩
    obtain ⟨hs, hdb⟩ := oddPart_decomposition_bounds hm hd
    refine ⟨⟨s, Nat.lt_succ_of_le hs⟩, ⟨d, Nat.lt_succ_of_le hdb⟩, hm, hd, ?_⟩
    rcases hc with h | ⟨r, hrs, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨r, hrs⟩, hr⟩

theorem strongLucasBool_spec (n : ℕ) (P Q : ZMod n) :
    strongLucasBool n P Q = true ↔ StrongLucas n P Q := by
  simp only [strongLucasBool, decide_eq_true_eq]
  constructor
  · rintro ⟨t, e, hm, he, hc⟩
    refine ⟨t, e, hm, he, ?_⟩
    rcases hc with h | ⟨r, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, r.isLt, hr⟩
  · rintro ⟨t, e, hm, he, hc⟩
    obtain ⟨ht, heb⟩ := oddPart_decomposition_bounds hm he
    refine ⟨⟨t, Nat.lt_succ_of_le ht⟩, ⟨e, Nat.lt_succ_of_le heb⟩, hm, he, ?_⟩
    rcases hc with h | ⟨r, hrs, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨r, hrs⟩, hr⟩

theorem sqrt_guard_iff (n : ℕ) : n ≠ n.sqrt ^ 2 ↔ ∀ a : ℕ, n ≠ a ^ 2 := by
  constructor
  · intro hn a ha
    apply hn
    simp [ha, Nat.sqrt_eq']
  · intro hn
    exact hn n.sqrt

def selectedStopGuardsBool (n k : ℕ) : Bool :=
  decide (¬ (1 < (selfridgeD k).natAbs.gcd n ∧ (selfridgeD k).natAbs.gcd n < n) ∧
    (selfridgeQ k).natAbs.gcd n = 1)

theorem selectedStopGuardsBool_spec (n k : ℕ) :
    selectedStopGuardsBool n k = true ↔
      NoProperFactorAt n k ∧ (selfridgeQ k).natAbs.gcd n = 1 := by
  simp only [selectedStopGuardsBool, decide_eq_true_eq, NoProperFactorAt]

/-- Shared executable wrapper. A proper factor at the first stop rejects,
even if the Jacobi condition at that index would also request selection. -/
def guardedBool (base : ℕ → Bool)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Bool) (n : ℕ) : Bool :=
  if n = 2 then true
  else if 3 ≤ n ∧ Odd n ∧ n ≠ n.sqrt ^ 2 then
    match boundedFirstStop n with
    | none => false
    | some k => selectedStopGuardsBool n k && base n &&
        lucas n 1 (selfridgeQ k : ZMod n)
  else false

theorem guardedBool_spec (base : ℕ → Bool)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Bool)
    (baseP : ℕ → Prop) (lucasP : (n : ℕ) → ZMod n → ZMod n → Prop)
    (hb : ∀ n, base n = true ↔ baseP n)
    (hl : ∀ n P Q, lucas n P Q = true ↔ lucasP n P Q) (n : ℕ) :
    guardedBool base lucas n = true ↔ GuardedAccepts baseP lucasP n := by
  by_cases htwo : n = 2
  · subst n
    simp [guardedBool, GuardedAccepts]
  · unfold guardedBool
    rw [if_neg htwo]
    by_cases hg : 3 ≤ n ∧ Odd n ∧ n ≠ n.sqrt ^ 2
    · rw [if_pos hg]
      have hnsq : ∀ a : ℕ, n ≠ a ^ 2 := (sqrt_guard_iff n).mp hg.2.2
      have hneq : n ≠ 9 := by
        intro hnine
        apply hnsq 3
        norm_num [hnine]
      cases hs : boundedFirstStop n with
      | none =>
          exact False.elim ((boundedFirstStop_ne_none hg.1 hg.2.1 hneq) hs)
      | some k =>
          simp only [Bool.and_eq_true, selectedStopGuardsBool_spec, hb, hl]
          constructor
          · rintro ⟨⟨⟨hproper, hQ⟩, hbase⟩, hLucas⟩
            have hselected : Selected n k := selected_of_boundedFirstStop hs hproper
            exact Or.inr ⟨k, ⟨hg.1, hg.2.1, hnsq, hselected, hQ⟩, hbase, hLucas⟩
          · rintro (h2 | ⟨j, hinput, hbase, hLucas⟩)
            · exact False.elim (htwo h2)
            · obtain ⟨hj, hproper⟩ := (selected_iff_boundedFirstStop hg.1 hg.2.1 hneq).mp
                hinput.2.2.2.1
              have hjk : j = k := by rw [hs] at hj; exact Option.some.inj hj.symm
              subst j
              exact ⟨⟨⟨hproper, hinput.2.2.2.2⟩, hbase⟩, hLucas⟩
    · rw [if_neg hg]
      simp only [Bool.false_eq_true, false_iff]
      rintro (h2 | ⟨k, hinput, _hbase, _hLucas⟩)
      · exact htwo h2
      · exact hg ⟨hinput.1, hinput.2.1, (sqrt_guard_iff n).mpr hinput.2.2.1⟩

def bpswWW (n : ℕ) : Bool := guardedBool fermat2Bool ordinaryLucasBool n
def bpswSW (n : ℕ) : Bool := guardedBool strongMR2Bool ordinaryLucasBool n
def bpswWS (n : ℕ) : Bool := guardedBool fermat2Bool strongLucasBool n
def bpswSS (n : ℕ) : Bool := guardedBool strongMR2Bool strongLucasBool n

theorem bpswWW_spec (n : ℕ) : bpswWW n = true ↔ AcceptsWW n :=
  guardedBool_spec fermat2Bool ordinaryLucasBool Fermat2 OrdinaryLucas
    fermat2Bool_spec ordinaryLucasBool_spec n

theorem bpswSW_spec (n : ℕ) : bpswSW n = true ↔ AcceptsSW n :=
  guardedBool_spec strongMR2Bool ordinaryLucasBool StrongMR2 OrdinaryLucas
    strongMR2Bool_spec ordinaryLucasBool_spec n

theorem bpswWS_spec (n : ℕ) : bpswWS n = true ↔ AcceptsWS n :=
  guardedBool_spec fermat2Bool strongLucasBool Fermat2 StrongLucas
    fermat2Bool_spec strongLucasBool_spec n

theorem bpswSS_spec (n : ℕ) : bpswSS n = true ↔ AcceptsSS n :=
  guardedBool_spec strongMR2Bool strongLucasBool StrongMR2 StrongLucas
    strongMR2Bool_spec strongLucasBool_spec n

/-- Kernel-checked reduction of the special input 2 and basic input guards.
The square/selector paths also have the general proved wrapper bridge. -/
theorem executable_small_checks :
    ([0, 1, 2, 4].map fun n =>
      (bpswWW n, bpswSW n, bpswWS n, bpswSS n)) =
    [(false, false, false, false), (false, false, false, false),
     (true, true, true, true), (false, false, false, false)] := by
  decide

-- Runtime regression, not a proof term: Mathlib compiles jacobiSym using
-- its proved fastJacobiSym csimp identity. Kernel reduction of the opaque
-- mathematical Jacobi definition is not used as a certificate here.
#eval [0, 1, 2, 3, 4, 5, 9, 15].map fun n =>
  (n, bpswWW n, bpswSW n, bpswWS n, bpswSS n)

#print axioms oddPart_decomposition_bounds
#print axioms strongMR2Bool_spec
#print axioms strongLucasBool_spec
#print axioms guardedBool_spec
#print axioms bpswWW_spec
#print axioms bpswSW_spec
#print axioms bpswWS_spec
#print axioms bpswSS_spec
#print axioms executable_small_checks

end BPSW
