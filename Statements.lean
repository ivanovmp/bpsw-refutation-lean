import Variants.AllRefutations

/-!
The statements to check. "Pass" is a proposition about arithmetic.
Each bridge below proves an equivalence to an executable Boolean test.
Indices start at 0. Congruences are equalities in ZMod n.
-/

namespace BPSW.Statements
open BPSW.Variants

/- 1. Lucas sequences. These equations check the imported functions used below. -/
theorem recurrence {R : Type*} [CommRing R] (p q : R) (i : ℕ) :
    lucasU p q 0 = 0 ∧ lucasU p q 1 = 1 ∧
    lucasV p q 0 = 2 ∧ lucasV p q 1 = p ∧
    lucasU p q (i+2) = p * lucasU p q (i+1) - q * lucasU p q i ∧
    lucasV p q (i+2) = p * lucasV p q (i+1) - q * lucasV p q i := by
  simp only [lucasU, lucasV, and_self]

/- 2. Selfridge parameters. D starts at 5, -7, 9, -11, 13, -15, ...
Method A takes P = 1. Method A* changes P and Q only at the first index. -/
def D (k : ℕ) : ℤ := (-1 : ℤ) ^ k * ((2 * k + 5 : ℕ) : ℤ)
def Q (k : ℕ) : ℤ := (1 - D k) / 4
def Pstar (k : ℕ) : ℤ := if k = 0 then 5 else 1
def Qstar (k : ℕ) : ℤ := if k = 0 then 5 else Q k

def guards (n k : ℕ) (q : ℤ) : Prop :=
  3 ≤ n ∧ Odd n ∧ (∀ a : ℕ, n ≠ a ^ 2) ∧
    ((jacobiSym (D k) n = -1 ∧ ∀ j < k, jacobiSym (D j) n ≠ -1) ∧
      ∀ j ≤ k, ¬ (1 < Nat.gcd (D j).natAbs n ∧ Nat.gcd (D j).natAbs n < n)) ∧
    Nat.gcd q.natAbs n = 1

/- 3. The base-2 and Lucas conditions. -/
def fermat (n : ℕ) : Prop := (2 : ZMod n) ^ (n - 1) = 1

def mr (n : ℕ) : Prop :=
  ∃ s d : ℕ, n - 1 = 2 ^ s * d ∧ Odd d ∧
    ((2 : ZMod n) ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ (2 : ZMod n) ^ (2 ^ r * d) = -1)

def ordinary (n : ℕ) (p q : ZMod n) : Prop := lucasU p q (n + 1) = 0

def strong (n : ℕ) (p q : ZMod n) : Prop :=
  ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
    (lucasU p q e = 0 ∨ ∃ r : ℕ, r < t ∧ lucasV p q (2 ^ r * e) = 0)

/- 4. Six arithmetic statements. Each test accepts 2 separately. -/
def WW (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, guards n k (Q k) ∧ fermat n ∧ ordinary n 1 (Q k)
def SW (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, guards n k (Q k) ∧ mr n ∧ ordinary n 1 (Q k)
def WS (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, guards n k (Q k) ∧ fermat n ∧ strong n 1 (Q k)
def SS (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, guards n k (Q k) ∧ mr n ∧ strong n 1 (Q k)
def AStar (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, guards n k (Qstar k) ∧ mr n ∧ strong n (Pstar k) (Qstar k)

/-- Baillie, Fiori and Wagstaff (2021), section 6. No optional trial division. -/
def Enhanced2021 (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, guards n k (Qstar k) ∧ mr n ∧ strong n (Pstar k) (Qstar k) ∧
    lucasV (Pstar k : ZMod n) (Qstar k : ZMod n) (n + 1) = 2 * (Qstar k : ZMod n) ∧
    (Qstar k : ZMod n) ^ ((n + 1) / 2) =
      (Qstar k : ZMod n) * (jacobiSym (Qstar k) n : ZMod n)

/- 5. Every equivalence is checked for every natural input. -/
theorem WW_iff (n : ℕ) : WW_WeakBPSW.test n = true ↔ WW n :=
  WW_WeakBPSW.spec n

theorem SW_iff (n : ℕ) : SW_StrongMRWeakLucas.test n = true ↔ SW n :=
  SW_StrongMRWeakLucas.spec n

theorem WS_iff (n : ℕ) : WS_WeakFermatStrongLucas.test n = true ↔ WS n :=
  WS_WeakFermatStrongLucas.spec n

theorem SS_iff (n : ℕ) : SS_StrongBPSW_MethodA.test n = true ↔ SS n :=
  SS_StrongBPSW_MethodA.spec n

theorem AStar_iff (n : ℕ) : SS_StrongBPSW_MethodAStar.test n = true ↔ AStar n :=
  SS_StrongBPSW_MethodAStar.spec n

theorem Enhanced2021_iff (n : ℕ) : EnhancedBPSW_BFW2021.test n = true ↔ Enhanced2021 n :=
  EnhancedBPSW_BFW2021.spec n

/- 6. Main results in the arithmetic language of section 4. -/
theorem primes {p : ℕ} (hp : Nat.Prime p) :
    WW p ∧ SW p ∧ WS p ∧ SS p ∧ AStar p ∧ Enhanced2021 p := by
  obtain ⟨w, x, y, z, a, e⟩ := AllRefutations.all_six_accept_primes hp
  exact ⟨(WW_iff p).mp w, (SW_iff p).mp x, (WS_iff p).mp y, (SS_iff p).mp z,
    (AStar_iff p).mp a, (Enhanced2021_iff p).mp e⟩

theorem common (B : ℕ) :
    ∃ N a : ℕ, B < N ∧ B < a ∧ 1 < a ∧ a < N ∧ a.Prime ∧ a ∣ N ∧
      Squarefree N ∧ ¬ Nat.Prime N ∧
      WW N ∧ SW N ∧ WS N ∧ SS N ∧ AStar N ∧ Enhanced2021 N := by
  obtain ⟨n, a, b₁, b₂, ha, hn, hprime, hd, hs, hc, w, x, y, z, t, e⟩ :=
    AllRefutations.unbounded_common_composite_all_six B
  exact ⟨n, a, b₁, b₂, ha, hn, hprime, hd, hs, hc, (WW_iff n).mp w, (SW_iff n).mp x,
    (WS_iff n).mp y, (SS_iff n).mp z, (AStar_iff n).mp t, (Enhanced2021_iff n).mp e⟩

theorem refutations :
    (¬ ∀ n, WW n ↔ Nat.Prime n) ∧ (¬ ∀ n, SW n ↔ Nat.Prime n) ∧
    (¬ ∀ n, WS n ↔ Nat.Prime n) ∧ (¬ ∀ n, SS n ↔ Nat.Prime n) ∧
    (¬ ∀ n, AStar n ↔ Nat.Prime n) ∧ (¬ ∀ n, Enhanced2021 n ↔ Nat.Prime n) := by
  obtain ⟨n, _, _, _, _, _, _, _, _, hc, w, x, y, z, t, e⟩ := common 0
  exact ⟨fun h => hc ((h n).mp w), fun h => hc ((h n).mp x),
    fun h => hc ((h n).mp y), fun h => hc ((h n).mp z),
    fun h => hc ((h n).mp t), fun h => hc ((h n).mp e)⟩

end BPSW.Statements

#check BPSW.Statements.common
#check BPSW.Statements.refutations
#print axioms BPSW.Statements.recurrence
#print axioms BPSW.Statements.WW_iff
#print axioms BPSW.Statements.SW_iff
#print axioms BPSW.Statements.WS_iff
#print axioms BPSW.Statements.SS_iff
#print axioms BPSW.Statements.AStar_iff
#print axioms BPSW.Statements.Enhanced2021_iff
#print axioms BPSW.Statements.primes
#print axioms BPSW.Statements.common
#print axioms BPSW.Statements.refutations
