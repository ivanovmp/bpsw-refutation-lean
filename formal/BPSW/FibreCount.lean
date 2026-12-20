import BPSW.FibreSpan
import BPSW.DyadDigit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.FibreCount


open BPSW.DyadPhase
variable {N q U k j L : ℕ} {t : ℝ} {S : Finset ℕ}

def Same (L U k : ℕ) (x y : ℕ → ℝ) : Prop :=
  ∀ d ∈ Finset.Ioc 0 k, ⌊(↑(L*U^d:ℕ):ℝ)*x d⌋ ≡ ⌊(↑(L*U^d:ℕ):ℝ)*y d⌋
    [ZMOD (↑(L*U^d:ℕ):ℤ)]

theorem bound (hN : 6^200 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hL : 32 ≤ L)
    (hqN : q^40 ≤ N) (hT : (N:ℝ) ≤ |t|^3) (hk : |t|^6 ≤ (N:ℝ)^k)
    (hl : N^4 < (2*q*U)^5) (hj : N = 2^j)
    (hs : S ⊆ Finset.Ioc N (2*N))
    (he : ∀ n ∈ S, ∀ m ∈ S, Same L U k (coeff q t n) (coeff q t m)) :
    S.card ≤ 2^(1+j-j/20) := by
  obtain ⟨d,h₁,h₂,h₃,h₄,h₅⟩ := DyadDigit.exists_index hN hq hqN (abs_nonneg t) hT hk
  have hn : 1 ≤ N := (by decide : 1 ≤ (6:ℕ)^200).trans hN
  have ht : 0 < |t| := (by positivity : 0 < (6:ℝ)^(40*d)).trans_le h₅
  have hc := FibreSpan.card hn hq hU hL h₁ ht h₃ hs
    (fun n ha m hb => he n ha m hb d (Finset.mem_Ioc.mpr ⟨h₁,h₂⟩))
  have hp := DyadFibreCost.bound hn hq hU ht hT hl h₄ h₅ hc
  apply (Nat.pow_le_pow_iff_left (by decide : (20:ℕ) ≠ 0)).mp
  refine hp.trans ?_
  rw [hj,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

end BPSW.FibreCount

#check @BPSW.FibreCount.bound
#print axioms BPSW.FibreCount.bound
