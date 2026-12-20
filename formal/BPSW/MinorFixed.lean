import BPSW.MinorPrice
import BPSW.MinorTarget

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFixed


open Filter BPSW.MinorArray BPSW.MinorCell BPSW.MinorFill BPSW.MinorTarget
open BPSW.PairTags BPSW.BandFamily BPSW.TagChoice BPSW.MinorPower BPSW.MinorFilter

def tests (J b y : ℕ) {I : Finset ℕ} {P : ℕ → Finset ℕ} : Tests I P (width b+1) :=
  fun A x s => OK (MinorMenu.data J b y A) (probe x s)

theorem safe (J : ℕ) (hJ : 1 ≤ J) : ∀ᶠ b : ℕ in atTop,
    ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
    ∀ v, 2*(M b+1)*MinorBand.R J b I ≤ v →
      Safe (I:=I) (P:=P) (tests J b y) b (2^v) := by
  filter_upwards [MinorNumbers.eventual J hJ,eventually_ge_atTop (2^14+8+4*J)]
    with b he hb
  intro I P hf y hy v hv A _
  obtain ⟨hl,hu,_⟩ := sizes (by omega : 2^14 ≤ b)
  have hw : width b + 1 = M b := by unfold width; omega
  have hr := Nat.mul_le_mul_right (MinorBand.R J b I)
    (show width b+2 ≤ 2*(M b+1) by omega)
  obtain ⟨h0,h1⟩ := he I P hf y hy
  exact allowed _ (MinorMenu.legal hf hy (hr.trans hv) A)
    (MinorPrice.cost hf (by omega) (by omega) h0 h1 A)

def Estimate (J : ℕ) : Prop := ∀ᶠ b : ℕ in atTop,
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N k v L V S T D B, Box b N k v y L V S T D B →
    2*M b*MinorBand.R J b I ≤ n b → 2*(M b+1)*MinorBand.R J b I ≤ v →
    512*(n b)^2 ≤ k →
    ∀ r : ℕ → Tags I P, (∀ a ∈ tags I P y, product (r a) = a) →
      Signed b y L V I P S T D B (tests J b y) r

theorem need {J : ℕ} (hJ : 1 ≤ J) (h : Estimate J) : Need J := by
  filter_upwards [safe J hJ,h] with b hs he
  intro I P hf y hy N k v L V S T D B hx hl hu hk
  exact ⟨tests J b y,hs I P hf y hy v hu,he I P hf y hy N k v L V S T D B hx hl hu hk⟩

theorem not_correct_ss (h : Estimate 8000) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorTarget.not_correct_ss (need (by decide) h)

end BPSW.MinorFixed

#check @BPSW.MinorFixed.safe
#check @BPSW.MinorFixed.need
#check @BPSW.MinorFixed.not_correct_ss
#print axioms BPSW.MinorFixed.safe
#print axioms BPSW.MinorFixed.need
#print axioms BPSW.MinorFixed.not_correct_ss
