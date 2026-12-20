import BPSW.SignalMatrix
import BPSW.ArcCauchy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DiffCauchy


open scoped ComplexConjugate

theorem bound {Q V : ℕ} (F : ℕ → ℕ → ℂ) {s : ℂ} {R W : ℝ} (hq : 0 < Q)
    (hR : 0 ≤ R) (hQ : 1 ≤ (Q:ℝ)*R) (hw : 0 ≤ W) (hW : 4*R ≤ W^2)
    (hs : ∀ i < Q, (∑ n ∈ Finset.Ioc 0 (2*V), F i n) = s)
    (hd : ∀ i < Q, (∑ n ∈ Finset.Ioc 0 (2*V), ‖F i n‖^2) ≤ (V:ℝ))
    (hoff : ∀ i < Q, ∀ k < Q, i < k →
      ‖∑ n ∈ Finset.Ioc 0 (2*V), F i n * conj (F k n)‖ ≤ (V:ℝ)*R) :
    ‖s‖ ≤ (V:ℝ)*W := by
  let I := Finset.Ioc 0 (2*V)
  let E := Finset.range Q
  let H (i k : ℕ) := ∑ n ∈ I, F i n * conj (F k n)
  have he (i k : ℕ) : H i k = conj (H k i) := by
    simp only [H,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hr (i : ℕ) (hi : i ∈ E) : (∑ k ∈ E, ‖H i k‖) ≤ 2*(Q:ℝ)*V*R := by
    have h₁ := Finset.mem_range.mp hi
    have ht (k : ℕ) (hk : k ∈ E) :
        ‖H i k‖ ≤ (if k = i then (V:ℝ) else 0) + V*R := by
      have h₂ := Finset.mem_range.mp hk
      rcases lt_trichotomy i k with h | rfl | h
      · exact (hoff _ h₁ _ h₂ h).trans (le_add_of_nonneg_left (by split <;> positivity))
      · rw [if_pos rfl]
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_mul,Complex.norm_conj,← pow_two]
        exact (hd _ h₁).trans (le_add_of_nonneg_right (by positivity))
      · rw [he,Complex.norm_conj]
        exact (hoff _ h₂ _ h₁ h).trans (le_add_of_nonneg_left (by split <;> positivity))
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq' E i,if_pos hi,Finset.sum_const,
      nsmul_eq_mul,show E.card = Q from Finset.card_range Q]
    linarith only [mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg V)]
  have hen : (∑ n ∈ I, ‖∑ i ∈ E, F i n‖^2) ≤ 2*(Q:ℝ)*V*R*Q := by
    have hu := SignalMatrix.energy E I (fun _ => 1) F
    simp only [one_mul] at hu
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,← Complex.norm_real,hu]
    refine (SignalMatrix.schur E (fun _ => 1) H
      (fun i _ k _ => by rw [he i k,Complex.norm_conj]) hr).trans_eq ?_
    simp [E]
  have hi : (∑ n ∈ I, ∑ i ∈ E, F i n) = (Q:ℂ)*s := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i h => hs i (Finset.mem_range.mp h)).trans (by simp)
  have ht := (ArcCauchy.single I (fun n => ∑ i ∈ E, F i n)).trans
    (mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg _))
  rw [hi,norm_mul,Complex.norm_natCast,show I.card = 2*V by simp [I],Nat.cast_mul,
    Nat.cast_ofNat] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ) < Q)
  apply le_of_sq_le_sq _ (by positivity)
  exact ht.trans (by linarith only [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (Q:ℝ)^2*(V:ℝ)^2)])

end BPSW.DiffCauchy

#check @BPSW.DiffCauchy.bound
#print axioms BPSW.DiffCauchy.bound
