import BPSW.SignalOrdinary
import BPSW.SignalTask

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalNeed


open BPSW.ArcData BPSW.ArcTask BPSW.ArcNodes BPSW.SignalPhase BPSW.SignalBound BPSW.ArcGrid

def sparse (b Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℕ), (q,c) ∈ centers (b^64) →
    ∀ r ∈ offsets (width (modulus b) (b^64) Y), ∀ z x : ZMod q,
    let E := rare b (freq (degree b)) (short (modulus b) r (period b) Y A z)
    (∀ k ∈ E, ‖left (period b) H S D x k‖ ≤ 1/(b:ℝ)^240) ∧
    (∑ k ∈ E, ‖right c (period b) V T B z x k‖^2) ≤ (period b:ℝ)*(b:ℝ)^6

def request (b N Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  sparse b Y H V A S T D B ∧ minor b N Y A S T D B

theorem reduce {b N y H V : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}
    (d : Cell b (2*N) (2^y) (H*V) A S T D B) (hb : 32 ≤ b) (hy : y < b)
    (hA : ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : request b N (2^y) H V A S T D B) :
    ArcTask.request b N (2^y) (H*V) A S T D B := by
  have hh : 0 < H := Nat.pos_of_ne_zero fun ht => by have := d.hl; simp [ht] at this
  have hv : 0 < V := Nat.pos_of_ne_zero fun ht => by have := d.hl; simp [ht] at this
  have hm : degree b = period b*(2*N)*b^288 := by unfold degree; rw [d.hx]
  refine ⟨SignalTask.goal hb hy hh hv d.ha (fun u hu v h => (d.hu u hu v h).1.le) hA ?_,hs.2⟩
  intro q hq c hc r hr
  exact ⟨SignalOrdinary.bound d hb rfl hm c,fun z x => (hs.1 q c hc r hr z x).1,
    fun z x => (hs.1 q c hc r hr z x).2⟩

end BPSW.SignalNeed

#check @BPSW.SignalNeed.reduce
#print axioms BPSW.SignalNeed.reduce
