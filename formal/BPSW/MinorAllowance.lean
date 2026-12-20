import BPSW.MinorTemplate
import BPSW.MinorWeight
import BPSW.MinorClipSize
import BPSW.MinorArrowCount

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAllowance


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorTemplate BPSW.MinorLabel BPSW.MinorTarget BPSW.MinorPlace BPSW.MinorForward

theorem total_le (hf : Family J b I P) (hg : 244 ≤ BandGrid.g J b)
    (hy : (tags I P y).Nonempty) (r : ℕ → Tags I P)
    (hn : 32 ≤ N) (hq : N = 2*(n+1))
    (hm : 2*(m+1)*MinorBand.R J b I ≤ N) (hi : i ≤ m*MinorBand.R J b I) :
    (∑ z ∈ family r m n y i, ‖amp b y i z‖) ≤ (2:ℝ)^(6*N^2) := by
  let C := clip (span n i (2^y))
  let R := arrows (m:=m) r (tags I P y) (2^y) i C
  have hH : (2^i*2^y)^2 ≤ (2:ℕ)^N := by
    rw [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hy' := MinorMenu.band_size hf hy
    rw [mul_assoc,add_mul,one_mul] at hm
    omega
  have hc : C.card ≤ 2^(2*N) :=
    MinorClipSize.bound hn hq (Nat.one_le_iff_ne_zero.mpr (by positivity)) hH
  have hR : R.card ≤ (m+1)^I.card * 2^(6*N) := by
    refine (MinorArrowCount.card hf hg hy r i m C).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)).trans ?_)
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc] at hm
    omega
  have hr : (R.card:ℝ)*(1/(↑(m+1:ℕ):ℝ)^I.card) ≤ (2:ℝ)^(6*N) := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hR
  have hw : 1 ≤ (MinorProb.V I P)^(m+1) := one_le_pow₀ (MinorVertex.one_le hf)
  have hw0 : 0 ≤ MinorFactor.mass I P (m+1) := div_nonneg zero_le_one (zero_le_one.trans hw)
  have hw1 : MinorFactor.mass I P (m+1) ≤ 1 :=
    div_le_one_of_le₀ hw (zero_le_one.trans hw)
  refine (MinorWeight.sum_le (R:=R) (base I P (m+1) (span n i (2^y)))
    (source r) (target r) MinorNormal.finish n hw0 hw1 (by positivity : 0 ≤ 1/(↑(m+1:ℕ):ℝ)^I.card)
    (fun e he => MinorArrowCount.norm hf he)).trans ?_
  rw [← hq]
  refine (pow_le_pow_left₀ (by positivity) hr N).trans_eq ?_
  rw [← pow_mul,sq,mul_assoc]

end BPSW.MinorAllowance

#check @BPSW.MinorAllowance.total_le
#print axioms BPSW.MinorAllowance.total_le
