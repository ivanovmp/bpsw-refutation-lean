import BPSW.DiffChain
import BPSW.DiffShift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 280000
open scoped BigOperators Classical


namespace BPSW.DiffIterate


open BPSW.DiffChain BPSW.ArcNode

theorem bound {V B Q L S r : ℕ} {a b t : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hB : B ≤ 2*V) (hq : 0 < Q) (hs : 0 < S) (hl : Q*S ≤ L) (hv : L ≤ V)
    (ht : 1 ≤ t) (htq : t^(2^r) ≤ (Q:ℝ))
    (ha : 0 < a) (hb : 0 ≤ b) (hlo : 2*(Q:ℝ) ≤ V*((S:ℝ)^r*a))
    (hhi : 2*((L:ℝ)^r*b) ≤ 1) (hc : Chain V B r a b f g) :
    ‖∑ n ∈ Finset.Ioc V B, e (f n)‖ ≤ (V:ℝ)*(4/t) := by
  induction r generalizing B a b t f g with
  | zero =>
    simp only [pow_zero,pow_one,one_mul] at hlo hhi htq
    have hp : 0 < t := by linarith
    refine (base hc ha (by linarith)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ ha hp).mpr (by linarith only [hlo, htq, Nat.cast_nonneg (α := ℝ) Q])
  | succ r ih =>
    have hp : 0 < t := by linarith
    have ht' : 1 ≤ t^2 := one_le_pow₀ ht
    have htq' : (t^2)^(2^r) ≤ (Q:ℝ) := by
      rw [← pow_mul,← pow_succ']
      exact htq
    have h2 := (le_self_pow₀ ht' (by positivity : 2^r ≠ 0)).trans htq'
    refine DiffShift.bound (fun n => f n) (R := 4/t^2) hB hq hl hv (by positivity) ?_
      (by positivity) (by apply le_of_eq; ring) ?_
    · rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < t^2)]
      linarith only [h2, Nat.cast_nonneg (α := ℝ) Q]
    intro h hS hL
    by_cases hlt : h ≤ B
    · have h₁ : 0 < (h:ℝ) := Nat.cast_pos.mpr (hs.trans_le hS)
      have hd := shift hc (hs.trans_le hS) hlt
      suffices hh : ‖∑ n ∈ Finset.Ioc V (B-h), e (f n - f ((n:ℝ)+h))‖ ≤ (V:ℝ)*(4/t^2) by
        simpa only [Nat.cast_add] using hh
      refine ih (B := B-h) (a := h*a) (b := h*b) (t := t^2)
        (f := fun x => f x - f (x+h)) (g := fun i x => g i x - g i (x+h))
        ((Nat.sub_le B h).trans hB) ht' htq' (mul_pos h₁ ha)
        (mul_nonneg h₁.le hb) ?_ ?_ hd
      · refine hlo.trans ?_
        rw [pow_succ,mul_assoc ((S:ℝ)^r)]
        gcongr
      · refine le_trans ?_ hhi
        rw [pow_succ,mul_assoc ((L:ℝ)^r)]
        gcongr
    have hempty : Finset.Ioc V (B-h) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
        obtain ⟨_,_⟩ := Finset.mem_Ioc.mp hn
        omega
    rw [hempty,Finset.sum_empty,norm_zero]
    positivity

end BPSW.DiffIterate

#check @BPSW.DiffIterate.bound
#print axioms BPSW.DiffIterate.bound
