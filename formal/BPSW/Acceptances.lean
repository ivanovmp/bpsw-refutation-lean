import BPSW.ComponentImplications
import BPSW.Selfridge

/-! Four exact relational BPSW acceptance specifications with shared guards.
These theorems do not claim termination of an executable parameter search. -/

namespace BPSW

def InputGuards (n k : ℕ) : Prop :=
  3 ≤ n ∧ Odd n ∧ (∀ a : ℕ, n ≠ a ^ 2) ∧ Selected n k ∧
    (selfridgeQ k).natAbs.gcd n = 1

def GuardedAccepts (base : ℕ → Prop)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Prop) (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, InputGuards n k ∧ base n ∧ lucas n 1 (selfridgeQ k : ZMod n)

def AcceptsWW : ℕ → Prop := GuardedAccepts Fermat2 OrdinaryLucas
def AcceptsSW : ℕ → Prop := GuardedAccepts StrongMR2 OrdinaryLucas
def AcceptsWS : ℕ → Prop := GuardedAccepts Fermat2 StrongLucas
def AcceptsSS : ℕ → Prop := GuardedAccepts StrongMR2 StrongLucas

theorem guardedAccepts_mono {base₁ base₂ : ℕ → Prop}
    {lucas₁ lucas₂ : (n : ℕ) → ZMod n → ZMod n → Prop}
    (hb : ∀ n, base₁ n → base₂ n)
    (hl : ∀ n P Q, lucas₁ n P Q → lucas₂ n P Q)
    {n : ℕ} (h : GuardedAccepts base₁ lucas₁ n) :
    GuardedAccepts base₂ lucas₂ n := by
  rcases h with htwo | ⟨k, hg, hbase, hlucas⟩
  · exact Or.inl htwo
  · exact Or.inr ⟨k, hg, hb n hbase, hl n _ _ hlucas⟩

theorem acceptsSS_implies_SW {n : ℕ} (h : AcceptsSS n) : AcceptsSW n :=
  guardedAccepts_mono (fun _ hbase => hbase)
    (fun _ _ _ hl => strongLucas_implies_ordinaryLucas hl) h

theorem acceptsSS_implies_WS {n : ℕ} (h : AcceptsSS n) : AcceptsWS n :=
  guardedAccepts_mono (fun _ hb => strongMR2_implies_fermat2 hb)
    (fun _ _ _ hl => hl) h

theorem acceptsSW_implies_WW {n : ℕ} (h : AcceptsSW n) : AcceptsWW n :=
  guardedAccepts_mono (fun _ hb => strongMR2_implies_fermat2 hb)
    (fun _ _ _ hl => hl) h

theorem acceptsWS_implies_WW {n : ℕ} (h : AcceptsWS n) : AcceptsWW n :=
  guardedAccepts_mono (fun _ hb => hb)
    (fun _ _ _ hl => strongLucas_implies_ordinaryLucas hl) h

theorem acceptsSS_implies_WW {n : ℕ} (h : AcceptsSS n) : AcceptsWW n :=
  acceptsSW_implies_WW (acceptsSS_implies_SW h)

def Sound (accepts : ℕ → Prop) : Prop := ∀ n, accepts n → Nat.Prime n
def Complete (accepts : ℕ → Prop) : Prop := ∀ n, Nat.Prime n → accepts n
def Correct (accepts : ℕ → Prop) : Prop := ∀ n, accepts n ↔ Nat.Prime n
def HasCounterexample (accepts : ℕ → Prop) : Prop :=
  ∃ n, accepts n ∧ ¬ Nat.Prime n

theorem soundSS_of_soundWW (h : Sound AcceptsWW) : Sound AcceptsSS :=
  fun n hn => h n (acceptsSS_implies_WW hn)

theorem counterexampleWW_of_counterexampleSS (h : HasCounterexample AcceptsSS) :
    HasCounterexample AcceptsWW := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, acceptsSS_implies_WW hn, hnp⟩

/-- A soundness transfer alone cannot supply prime completeness of the stronger test. -/
theorem correctSS_of_correctWW_of_completeSS
    (hweak : Correct AcceptsWW) (hprime : Complete AcceptsSS) : Correct AcceptsSS := by
  intro n
  exact ⟨fun hn => (hweak n).mp (acceptsSS_implies_WW hn), hprime n⟩

theorem guardedAccepts_two (base : ℕ → Prop)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Prop) : GuardedAccepts base lucas 2 :=
  Or.inl rfl

theorem guardedAccepts_three_le_of_ne_two {base : ℕ → Prop}
    {lucas : (n : ℕ) → ZMod n → ZMod n → Prop} {n : ℕ}
    (h : GuardedAccepts base lucas n) (hne : n ≠ 2) : 3 ≤ n := by
  rcases h with htwo | ⟨k, hg, _hb, _hl⟩
  · exact False.elim (hne htwo)
  · exact hg.1

theorem acceptsWW_fermat2_of_ne_two {n : ℕ} (h : AcceptsWW n)
    (hne : n ≠ 2) : Fermat2 n := by
  rcases h with htwo | ⟨k, _hg, hb, _hl⟩
  · exact False.elim (hne htwo)
  · exact hb

/-- Uniform exclusion of every proper multiple of 5, using the real D=5 guard. -/
theorem no_guardedAccepts_of_five_dvd {base : ℕ → Prop}
    {lucas : (n : ℕ) → ZMod n → ZMod n → Prop} {n : ℕ}
    (hdiv : 5 ∣ n) (hlt : 5 < n) : ¬ GuardedAccepts base lucas n := by
  intro h
  rcases h with htwo | ⟨k, hg, _hb, _hl⟩
  · omega
  · exact no_selected_of_five_dvd hdiv hlt k hg.2.2.2.1

theorem no_weak_of_five_dvd {n : ℕ} (hdiv : 5 ∣ n) (hlt : 5 < n) :
    ¬ AcceptsWW n := no_guardedAccepts_of_five_dvd hdiv hlt

theorem no_strong_of_five_dvd {n : ℕ} (hdiv : 5 ∣ n) (hlt : 5 < n) :
    ¬ AcceptsSS n := no_guardedAccepts_of_five_dvd hdiv hlt

/-- All component tests use the same finite prefix of the real selector. -/
theorem guardedAccepts_parameter_bound {base : ℕ → Prop}
    {lucas : (n : ℕ) → ZMod n → ZMod n → Prop} {n j : ℕ}
    (h : GuardedAccepts base lucas n) (hne : n ≠ 2)
    (hdiv : (2 * j + 5) ∣ n) (hlt : 2 * j + 5 < n) :
    ∃ k, InputGuards n k ∧ (selfridgeD k).natAbs < 2 * j + 5 := by
  rcases h with htwo | ⟨k, hg, _hb, _hl⟩
  · exact False.elim (hne htwo)
  · exact ⟨k, hg, selected_abs_lt_of_proper_divisor hg.2.2.2.1 hdiv hlt⟩

#print axioms acceptsSS_implies_WW
#print axioms soundSS_of_soundWW
#print axioms counterexampleWW_of_counterexampleSS
#print axioms no_weak_of_five_dvd

end BPSW
