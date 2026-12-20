import BPSW.ArcTarget
import BPSW.ArcCell

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcTask


open BPSW.ArcData BPSW.ArcSums BPSW.ArcNodes BPSW.PairOverlap

def modulus (b : ℕ) := 2*2^b*(b^64).factorial
def period (b : ℕ) := 100*(b+1)
def degree (b : ℕ) := period b * 2^b * b^288

instance (b : ℕ) : NeZero (modulus b) :=
  ⟨by unfold modulus; have := Nat.factorial_pos (b^64); positivity⟩

def minor (b N Y : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ‖total (Finset.univ \ major (b^64) (b^64) Y (modulus b)) Y (good A) S T D B‖ ≤
    (N:ℝ)*Y/(b:ℝ)^10 / 4

def request (b N Y L : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ArcTarget.Goal (modulus b) b Y L (period b) (degree b) A S T D B ∧
  minor b N Y A S T D B

theorem reduce {b N y L : ℕ} {A S T : Finset ℕ} {D B : ℕ → ℝ}
    (d : Cell b (2*N) (2^y) L A S T D B) (hb : 32 ≤ b) (hy : y < b)
    (hbig : 8*b^288 ≤ 2^b) (hL : L ≤ N)
    (hA : ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : request b N (2^y) L A S T D B) :
    ArcCell.request b N (2^y) A S T D B := by
  obtain ⟨a,ha,hl,hr⟩ := hA
  obtain ⟨hfac,hG,hY,hcut,_⟩ := ArcModulus.bounds hb hy (rfl : 2^b = 2^b)
    (rfl : 2^y = 2^y) (rfl : b^64 = b^64) (rfl : modulus b = 2*2^b*(b^64).factorial)
    ⟨a,Finset.mem_Ico.mpr (d.ha a ha),hl,hr⟩
  have hx := d.hx
  have he : 2^y ≤ 2*N := hx.symm ▸ Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hy.le
  refine ArcCell.standard d.hb d.hY hG ⟨?_,hs.2⟩
  have hm : degree b = period b*(2*N)*b^288 := by unfold degree; rw [hx]
  refine (ArcTarget.bound d hb (by rw [hx]; exact hbig) rfl hm (by omega) he
    hY hfac hcut (by omega) hs.1).trans ?_
  gcongr

end BPSW.ArcTask

#check @BPSW.ArcTask.reduce
#print axioms BPSW.ArcTask.reduce
