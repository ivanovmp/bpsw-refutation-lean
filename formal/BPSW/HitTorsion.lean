import BPSW.PairTorsion
import BPSW.CutSample

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess

namespace BPSW.HitTorsion

variable {ι β : Type*} [Fintype ι] {d : ℕ} {M : Finset β} {l : Labels M}
    {P : Population ι l d} {a : Finset β}
    {V b j W : ℕ}

theorem bound {S Q : Finset ℕ} (hS : Primes S) (h : Q ⊆ S)
    (hv : PairTorsion.pairs S ≤ V) (hb : 0 < b) (hj : 0 < j)
    (hw : V * j^(b*(b+1)) ≤ W^(2*b)) :
    (∏ r ∈ Q, Nat.gcd (r-1) j) ≤ W := by
  have hp (r : ℕ) (hr : r ∈ S) : 1 < r := (hS r hr).one_lt
  have hh : 0 < PairTorsion.pairs S := Finset.prod_pos fun r hr =>
    Finset.prod_pos fun s _ => Nat.gcd_pos_of_pos_left (s-1) (Nat.sub_pos_of_lt (hp r hr))
  have hd := PairTorsion.divides S hp j b hj
  have hc := Nat.le_of_dvd (mul_pos hh (pow_pos hj _)) hd
  refine (Nat.pow_le_pow_iff_left (by omega : 2*b ≠ 0)).mp ?_
  have hd' := Finset.prod_dvd_prod_of_subset Q S (fun r => Nat.gcd (r-1) j) h
  have hu := Nat.le_of_dvd (Finset.prod_pos fun r _ => Nat.gcd_pos_of_pos_right (r-1) hj) hd'
  exact (Nat.pow_le_pow_left hu _).trans (hc.trans ((Nat.mul_le_mul_right _ hv).trans hw))

structure Control (V : ℕ) where
  b : ℕ
  pos : 0 < b
  cap : ℕ → ℕ
  h : ∀ j, 0 < j → V * j^(b*(b+1)) ≤ (cap j)^(2*b)

variable (C : Control V)

def room (A : Band P) : Prop :=
  ∀ j, 0 < j → j < A.q →
    A.L ^ ((P.s+1)*P.width) * P.X ^ A.h * C.cap j * P.X ^ A.e ≤ A.lo

theorem fits_of (A : Band P) (hs : (high l a).card ≤ P.k)
    (hv : PairTorsion.pairs (high l a) ≤ V) (hr : room C A) : fits A a := by
  refine ⟨hs, fun j hj hj' => le_trans ?_ (hr j hj hj')⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (bound (fun p hp => l.prime p (high_subset l a hp)) Finset.Subset.rfl hv C.pos hj (C.h j hj)))

def amount (d k L H J j : ℕ) :=
  d * (if j < J then min (H^3 * 2^k) (L^3 * 2^k * C.cap j) else H^3 * 2^k)

theorem size_le [NeZero d] (c : Cut P a) (L H J : ℕ)
    (hs : (high l a).card ≤ P.k) (hv : PairTorsion.pairs (high l a) ≤ V) (hj : 0 < j) :
    MixTest.size c L H J j ≤ amount C d P.k L H J j := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) ((Finset.card_le_card c.subT).trans hs)
  unfold MixTest.size amount
  refine Nat.mul_le_mul (MasterDraw.char_bound d) ?_
  split
  · exact min_le_min (Nat.mul_le_mul_left _ ht)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht)
        (bound (fun p hp => l.prime p (high_subset l a hp)) c.subT hv C.pos hj (C.h j hj)))
  · exact Nat.mul_le_mul_left _ ht

variable {T : Finset ℕ} {R : ℕ → ℕ}
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J : ℕ}

noncomputable def price (U : Input P r T m J) (L H : ℕ) :=
  ∑ j ∈ Finset.Ioc m J, (amount C d P.k L H J j : ℝ) * Real.sqrt (U.D.card + U.t j)

theorem loss_le [NeZero d] (U : Input P r T m J) (c : Cut P a) (L H : ℕ)
    (hs : (high l a).card ≤ P.k) (hv : PairTorsion.pairs (high l a) ≤ V) :
    loss U L H c ≤ price C U L H := by
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (size_le C c L H J hs hv ?_)) (Real.sqrt_nonneg _)
  exact (Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1

end BPSW.HitTorsion

#check @BPSW.HitTorsion.bound
#check @BPSW.HitTorsion.fits_of
#check @BPSW.HitTorsion.size_le
#check @BPSW.HitTorsion.loss_le
#print axioms BPSW.HitTorsion.bound
#print axioms BPSW.HitTorsion.fits_of
#print axioms BPSW.HitTorsion.size_le
#print axioms BPSW.HitTorsion.loss_le
