import BPSW.MinorTransfer
import BPSW.MinorFixed

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorMoment


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open Filter BPSW.MinorTarget BPSW.MinorPower BPSW.MinorTransfer BPSW.MinorFixed

def q (b : ℕ) := 2^(MinorPower.log b/7)

def Bound (J : ℕ) : Prop := ∀ᶠ b : ℕ in atTop,
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N k v L V S T D B, Box b N k v y L V S T D B →
    2*M b*MinorBand.R J b I ≤ n b → 2*(M b+1)*MinorBand.R J b I ≤ v →
    512*(n b)^2 ≤ k →
    ∀ r : ℕ → Tags I P, (∀ a ∈ tags I P y, product (r a) = a) →
      ∀ i ≤ width b * MinorBand.R J b I,
      ret (tests J b y) r b y i L V (q b)*(b:ℝ)^(26*n b) ≤ 16*↑(2^i*2^y*L:ℕ)*V

theorem vanish (h : Family J b I P) (hi : m * MinorBand.R J b I < i)
    (F : Tests I P (m+1)) (r : ℕ → Tags I P) (S T : Finset ℕ) (D B : ℕ → ℝ)
    (A : Finset ℕ) (Y : ℕ) :
    MinorLayer.sum b Y A (MinorMask.coeff S T D B (MinorPieces.piece F r i)) = 0 := by
  rw [flat]
  refine Finset.sum_eq_zero fun e he => ?_
  have hlt : total e.2.2.2 < 2^i :=
    (MinorPieces.size h _).2.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  exact (hlt.not_ge (MinorGeometry.dyad h he).1).elim

theorem estimate {J : ℕ} (hm : Bound J) : MinorFixed.Estimate J := by
  filter_upwards [hm,MinorBand.product J,BandGrid.grows J 244,
    eventually_ge_atTop (2^28:ℕ)] with b he ht hg hb
  intro I P hf y hy N k v L V S T D B hx h1 h2 h3 r hr i _
  by_cases hi : i ≤ width b * MinorBand.R J b I
  · have hn : n b = 2*2^(MinorPower.log b/7) := by rw [n,MinorPower.j,pow_succ']
    have hj : 28 ≤ MinorPower.log b := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
    have hj' : 32 ≤ (2:ℕ)*2^(MinorPower.log b/7) :=
      Nat.mul_le_mul_left 2 (show 2^4 ≤ (2:ℕ)^(MinorPower.log b/7) from
        Nat.pow_le_pow_right (by decide) (by omega))
    have hw : width b+1 = M b := by
      have hh := (sizes (by omega : 2^14 ≤ b)).1
      unfold width
      omega
    have hl := MinorMenu.band_size hf hy
    have hp : (2^i*2^y)^2 ≤ (2:ℕ)^(2*2^(MinorPower.log b/7)) := by
      rw [← pow_add,← pow_mul,← hn]
      apply Nat.pow_le_pow_right (by decide)
      rw [← hw,mul_assoc,add_mul,one_mul] at h1
      omega
    have hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v := by
      intro t ht' p hp'
      have hl' : BandGrid.hi J b t ≤ MinorBand.R J b I :=
        Finset.single_le_sum (f:=BandGrid.hi J b) (fun _ _ => Nat.zero_le _) ht'
      have hh := Nat.le_mul_of_pos_left (MinorBand.R J b I)
        (by omega : 0 < 2*(M b+1))
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hf.band t ht' hp')).1).2.trans
        (Nat.pow_le_pow_right (by decide) (hl'.trans (hh.trans h2)))
    have hv := (Nat.mul_le_mul_right (MinorBand.R J b I)
      (show width b ≤ 2*(M b+1) by omega)).trans h2
    have hm' := he I P hf y hy N k v L V S T D B hx h1 h2 h3 r hr i hi
    rw [hn] at hm'
    exact transfer hx hf hg (by omega) hv (ht I P hf) hW hr hj' hp hm'
  rw [vanish hf (by omega : width b * MinorBand.R J b I < i),norm_zero]
  positivity

theorem not_correct_ss (h : Bound 8000) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorFixed.not_correct_ss (estimate h)

end BPSW.MinorMoment

#check @BPSW.MinorMoment.vanish
#check @BPSW.MinorMoment.estimate
#check @BPSW.MinorMoment.not_correct_ss
#print axioms BPSW.MinorMoment.vanish
#print axioms BPSW.MinorMoment.estimate
#print axioms BPSW.MinorMoment.not_correct_ss
