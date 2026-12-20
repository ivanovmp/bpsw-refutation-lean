import BPSW.GramDual
import BPSW.SignalPhase

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramRight


open scoped ComplexConjugate
open BPSW.SignalPhase

noncomputable def mat (P V : ℕ) (k l : ℤ) :=
  ∑ v ∈ Finset.Ioc V (2*V), rot P V k v * conj (rot P V l v)

theorem bound {q : ℕ} [NeZero q] {P V b : ℕ} {E : Finset ℤ} {T : Finset ℕ}
    {B : ℕ → ℝ} (hv : 0 < V) (ht : T ⊆ Finset.Ioc V (2*V))
    (hb : ∀ v ∈ T, |B v| ≤ (b:ℝ)^2)
    (hr : ∀ k ∈ E, (∑ l ∈ E, ‖mat P V k l‖) ≤ (V:ℝ)*P*(b:ℝ)^2)
    (c : ℕ) (z x : ZMod q) :
    (∑ k ∈ E, ‖right c P V T B z x k‖^2) ≤ (P:ℝ)*(b:ℝ)^6 := by
  let I := Finset.Ioc V (2*V)
  let a (v : ℕ) := if v ∈ T then (B v:ℂ) * twist c z (x*v) else 0
  have ha (v : ℕ) : ‖a v‖^2 ≤ (b:ℝ)^4 := by
    by_cases h : v ∈ T
    · simp only [a,if_pos h,twist,norm_mul,ArcOrtho.norm_char,mul_one,
        Complex.norm_real,Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb v h) 2).trans_eq (by ring)
    · simp only [a,if_neg h,norm_zero]
      norm_num
  have hs : (∑ v ∈ I, ‖a v‖^2) ≤ (V:ℝ)*(b:ℝ)^4 := by
    have hc : I.card = V := by unfold I; rw [Nat.card_Ioc]; omega
    refine (Finset.sum_le_sum fun v (_ : v ∈ I) => ha v).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,hc]
  have hid (k : ℤ) : right c P V T B z x k =
      (∑ v ∈ I, a v * rot P V k v)/(V:ℂ) := by
    unfold right
    congr 1
    rw [← Finset.sum_subset (show T ⊆ I from ht) (f := fun v => a v * rot P V k v)
      (fun v _ hv' => by simp [a,hv'])]
    exact Finset.sum_congr rfl fun v h => by simp only [a,if_pos h]
  simp only [hid,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  apply (div_le_iff₀ (by positivity : 0 < (V:ℝ)^2)).mpr
  exact (GramDual.bound E I (rot P V) a (by positivity : 0 ≤ (V:ℝ)*P*(b:ℝ)^2) hr).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (V:ℝ)*P*(b:ℝ)^2)).trans_eq (by ring))

end BPSW.GramRight

#check @BPSW.GramRight.bound
#print axioms BPSW.GramRight.bound
