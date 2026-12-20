import BPSW.MixBucket
import BPSW.MixCommon
import BPSW.MixSuccess

set_option Elab.async false
set_option maxHeartbeats 470000
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MixSpectrum BPSW.MixIncidence BPSW.MixSuccess BPSW.MixBucket

namespace BPSW.MixInput

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d}
    {W : ℕ → Finset ℕ} {Y B J m w : ℕ} {T : Finset ℕ}

theorem fee_le (B Y : ℕ) {w F : ℝ} (hw : 0 < w) (hf : w ≤ F) :
    MixCommon.fee B Y F ≤
      4 ^ (B+B) * (2 * (Y:ℝ))^2 * w ^ (-29/100 : ℝ) := by
  have hp := hw.trans_le hf
  have he : MixCommon.fee B Y F =
      4 ^ (B+B) * (2 * (Y:ℝ))^2 * F ^ (-29/100 : ℝ) := by
    unfold MixCommon.fee
    rw [show (-29/100 : ℝ) = 21/100 - 1/2 by norm_num,Real.rpow_sub hp,
      Real.sqrt_eq_rpow]
    ring
  exact he.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hw hf (by norm_num)) (by positivity))

noncomputable def budget (T : Finset ℕ) (B Y w n : ℕ) : ℝ :=
  (↑(T.card * (B * (2 * (Y / w + 1))) : ℕ) : ℝ) +
    (↑(n+1 : ℕ) : ℝ) * (4 ^ (B+B) * (2 * (Y:ℝ))^2 * (w:ℝ) ^ (-29/100 : ℝ))

/-- The arithmetic and numerical hypotheses suffice for the complete
mixed test, with no power-mean, spectrum or pair-count hypotheses. -/
theorem build [Nonempty ι] (h : Data T W Y B)
    (r : ∀ a, ℕ → (ZMod (modulus (W a)))ˣ)
    (hr : ∀ b ∈ T, ∀ i, (r b (P.b i) : ZMod (modulus (W b))) = P.b i)
    (hw : ∀ b ∈ T, ∀ p ∈ W b, w ≤ p) (hw' : 0 < w)
    (hm : m < J) (hJ : J ≤ P.qmax) (hmax : 1000 * log J ≤ log P.X)
    (t : ℕ → ℝ) (ht : ∀ j ∈ Finset.Ioc m J, 0 < t j)
    (hlower : 100 * log 2 ≤ log w / 3) (hsep : 100 * log P.X ≤ log w) (n : ℕ)
    (hcap : 23 * log ((2:ℝ)^n * w) / (10 * log P.X) + 1 ≤ (P.X : ℝ) ^ (1 / 200 : ℝ))
    (hbig : (Y:ℝ)^4 ≤ 2^n * w) :
    ∃ U : Input P r T m J, U.C = cap Y B J ∧ U.t = t ∧
      (U.D.card : ℝ) ≤ budget T B Y w n := by
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw'
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨v,hv,hcov⟩ := TestWindow.exists_dyadic P.hX hw1 hlower hsep n hcap
  have hcov' := MixBucket.cover (P := P) h.prime h.prod (F := (w:ℝ))
    (fun b hb p hp => Nat.cast_le.mpr (hw b hb p hp)) v
    (fun z hz hz' => hcov z hz (hz'.trans hbig))
  let D := bad P W T J v
  let U : Input P r T m J := {
    D := D
    C := cap Y B J
    t := t
    pos := ht
    lt := hm
    max := hJ
    card := fun j hj b hb => MixBucket.count (W := W) (h.prime b hb)
      (h.count b hb) (h.prod b hb) ((Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1)
    reg := fun j hj => regular_of_windows P W r h.prime hr v hcov'
      ((Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1) (Finset.mem_Ioc.mp hj).2 }
  refine ⟨U,rfl,rfl,?_⟩
  have hh := MixCommon.bound P h hw hw' ((Nat.zero_le m).trans_lt hm) hmax v
  refine hh.trans (add_le_add le_rfl ?_)
  let C := (4:ℝ) ^ (B+B) * (2 * Y)^2 * (w:ℝ) ^ (-29/100 : ℝ)
  calc
    _ ≤ ∑ _i : Fin (n+1), C := by
      refine Finset.sum_le_sum fun i _ => fee_le B Y hw0 ?_
      rw [hv]
      exact le_mul_of_one_le_left hw0.le (one_le_pow₀ (by norm_num))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end BPSW.MixInput

#check @BPSW.MixInput.fee_le
#check @BPSW.MixInput.build
#print axioms BPSW.MixInput.fee_le
#print axioms BPSW.MixInput.build
