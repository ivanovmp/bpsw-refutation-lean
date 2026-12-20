import BPSW.FreezeFixed

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginDyad


variable {f : ℕ → ℝ} {a b : ℕ} {C : ℝ}

theorem one (hf : ∀ i, 0 ≤ f i) (a : ℕ)
    (h : ∑ i ∈ Finset.Icc 1 (2^(a+1)), f i ≤ C * (↑(2^(a+1):ℕ):ℝ)) :
    ∑ i ∈ Finset.Ioc (2^a) (2^(a+1)), f i / i ≤ 2*C := by
  have hp : (0:ℝ) < ↑(2^a:ℕ) := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.Ioc (2^a) (2^(a+1)), f i / (↑(2^a:ℕ):ℝ) := by
      exact Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (hf _) hp
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).1.le)
    _ ≤ C * (↑(2^(a+1):ℕ):ℝ) / (↑(2^a:ℕ):ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right (le_trans ?_ h) hp.le
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1,
          (Finset.mem_Ioc.mp hi).2⟩) (fun i _ _ => hf i)
    _ = _ := by rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]; field_simp

theorem interval (hf : ∀ i, 0 ≤ f i) (hab : a ≤ b)
    (h : ∀ y : ℕ, 2^a ≤ y → ∑ i ∈ Finset.Icc 1 y, f i ≤ C * y) :
    ∑ i ∈ Finset.Ioc (2^a) (2^b), f i / i ≤ 2*C*↑(b-a:ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hab
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ b)
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hl hu,Finset.sum_union
      (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    refine (add_le_add ih (one hf b (h _ (hl.trans hu)))).trans_eq ?_
    rw [show b+1-a = b-a+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

end BPSW.MarginDyad

#check @BPSW.MarginDyad.one
#check @BPSW.MarginDyad.interval
#print axioms BPSW.MarginDyad.one
#print axioms BPSW.MarginDyad.interval
