import BPSW.StairError
import BPSW.StairBand
import BPSW.MarginBeta

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairTriangle


open BPSW.SlotReplace BPSW.ShiftTriangle BPSW.MarginCut BPSW.StairPartition BPSW.StairError

noncomputable def term (G D B : Weight) (u v : ℕ) := G (u*v) * D u * B v

noncomputable def stair (N b k Q : ℕ) (F : ℕ → ℕ → ℝ) :=
  (1/(N:ℝ)) * ∑ i ∈ indices b k, rectangles N (2^i) Q F

variable {N b k q : ℕ} {G D B : Weight} {A : ℝ}

theorem expand (G D B : Weight) (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) :
    tri N G (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) =
      (1/(N:ℝ)) * ∑ i ∈ indices b k,
        ∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), full N (term G D B) u := by
  have he : 2*N = 2^b := by
    rw [hN,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [tri,← dyads _ hk,← he,Finset.sdiff_eq_filter,Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hp := (Finset.mem_Icc.mp hu).1
  by_cases h : u ∈ lost b k
  · simp [h]
  simp only [if_neg h,if_pos h]
  have hset : Finset.Ioc (N/u) (2*N/u) =
      (Finset.Icc 1 (2*N/u)).filter (fun v => N < u*v) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Icc,Nat.div_lt_iff_lt_mul hp,
      mul_comm v u]
    have he' : N < u*v → 1 ≤ v := by
      intro hx
      exact Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hx)
    exact ⟨fun ⟨h1,h2⟩ => ⟨⟨he' h1,h2⟩,h1⟩,fun ⟨h1,h2⟩ => ⟨h2,h1.2⟩⟩
  rw [full,hset,Finset.sum_filter]
  rfl

theorem price (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k) (ha : 0 ≤ A)
    (hf : ∀ u v : ℕ, 0 < u → v ∈ Finset.Ioc (N/u) (2*N/u) → |term G D B u v| ≤ A * |D u|)
    (hs : ∀ y : ℕ, 2^k ≤ y → ∑ u ∈ Finset.Icc 1 y, |D u| ≤ 9 * y) :
    |tri N G (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) -
      stair N b k (2^q) (term G D B)| ≤ 72*A*b/(↑(2^q:ℕ):ℝ) := by
  have hn : 0 < N := by rw [hN]; positivity
  rw [expand G D B hN hk,stair,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 1/(N:ℝ)),← Finset.sum_sub_distrib]
  let L := 72*A*N/(↑(2^q:ℕ):ℝ)
  have he (i : ℕ) (hi : i ∈ indices b k) :
      |(∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), full N (term G D B) u) -
        rectangles N (2^i) (2^q) (term G D B)| ≤ L := by
    obtain ⟨hj,hH,hJ,_,_⟩ := StairBand.bounds hk hi
    have hqi : q ≤ i := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hH)
    rw [pow_succ']
    exact band (hN.trans hj) (by positivity)
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hq)).trans hJ)
      (by positivity) (pow_dvd_pow 2 hqi) ha
      (fun u hu v hv => hf u v ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hv)
      (hs _ (hH.trans (Nat.le_mul_of_pos_left _ (by decide))))
  refine le_trans (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)) (by positivity)) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hl : 0 ≤ L := by unfold L; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card b k)) hl) (by positivity)).trans_eq ?_
  unfold L
  field_simp

end BPSW.StairTriangle

#check @BPSW.StairTriangle.expand
#check @BPSW.StairTriangle.price
#print axioms BPSW.StairTriangle.expand
#print axioms BPSW.StairTriangle.price
