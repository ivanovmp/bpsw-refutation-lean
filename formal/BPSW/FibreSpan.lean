import BPSW.FibreSpace
import BPSW.DyadFibreCost

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.FibreSpan


open BPSW.DyadPhase BPSW.DyadFibreCost
variable {N q U d L m n : ℕ} {t : ℝ}

theorem distance (hN : 1 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hL : 32 ≤ L)
    (hd : 1 ≤ d) (ht : 0 < |t|) (hx : |t| * (q:ℝ)^d < (N:ℝ)^d)
    (hn : N < n) (hm : m ≤ 2*N) (hnm : n ≤ m)
    (he : ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t n d⌋ ≡ ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t m d⌋
      [ZMOD (↑(L*U^d:ℕ):ℤ)]) :
    (m:ℝ) - n ≤ N * cost N q U d |t| := by
  have hl : 4 ≤ L*U^d := (by omega : 4 ≤ L).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hi := FibreSpace.close hl (FibreSpace.small hd hn hx) (FibreSpace.small hd (hn.trans_le hnm) hx) he
  rw [Nat.cast_mul,Nat.cast_pow] at hi
  have hp : 2*Real.pi*n ≤ (L:ℝ)*N := by
    have h₁ : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (hnm.trans hm)
    have h₂ : (32:ℝ) ≤ L := by exact_mod_cast hL
    exact (mul_le_mul (by linarith [Real.pi_le_four] : 2*Real.pi ≤ 8) h₁ (by positivity)
      (by norm_num)).trans (by nlinarith)
  have hc : (m:ℝ)^d ≤ 3^d*(N:ℝ)^d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m ≤ 3*N by omega)) _
  have he' := (FibreSpace.spacing hd (by omega : 0 < n) hnm q t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hp hc (by positivity) (by positivity)) (abs_nonneg _))
  rw [cost,← mul_div_assoc,le_div_iff₀ (by positivity),mul_pow]
  calc
    _ = ((m:ℝ)-n) * (|t| * (q:ℝ)^d) * (U:ℝ)^d := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (U:ℝ)^d)).trans (by
      have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (N:ℝ)*(3^d*(N:ℝ)^d))
      linarith only [hh])

theorem card {S : Finset ℕ}
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hL : 32 ≤ L)
    (hd : 1 ≤ d) (ht : 0 < |t|) (hx : |t| * (q:ℝ)^d < (N:ℝ)^d)
    (hs : S ⊆ Finset.Ioc N (2*N))
    (he : ∀ n ∈ S, ∀ m ∈ S,
      ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t n d⌋ ≡ ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t m d⌋
      [ZMOD (↑(L*U^d:ℕ):ℤ)]) :
    (S.card:ℝ) ≤ 1 + N * cost N q U d |t| := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero]
    unfold cost
    positivity
  let a := S.min' h
  let b := S.max' h
  have ha := S.min'_mem h
  have hb := S.max'_mem h
  have hh : a ≤ b := S.min'_le b hb
  have ht' := distance hN hq hU hL hd ht hx (Finset.mem_Ioc.mp (hs ha)).1
    (Finset.mem_Ioc.mp (hs hb)).2 hh (he a ha b hb)
  have hc : S ⊆ Finset.Icc a b :=
    fun n hn => Finset.mem_Icc.mpr ⟨S.min'_le n hn,S.le_max' n hn⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hc)).trans ?_
  rw [Nat.card_Icc,Nat.cast_sub (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
  change (b:ℝ)-a ≤ _ at ht'
  linarith

end BPSW.FibreSpan

#check @BPSW.FibreSpan.distance
#check @BPSW.FibreSpan.card
#print axioms BPSW.FibreSpan.distance
#print axioms BPSW.FibreSpan.card
