import BPSW.SieveChebyshev
import BPSW.BoxWeight

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight

namespace BPSW.BoxMass

def band (L U : ℕ) := (Finset.Ioc L U).filter Nat.Prime
noncomputable def lower (k t : ℕ) := (1 / (4*(t:ℝ)))^k

theorem blocks : ∃ T₀ : ℕ, ∀ L n : ℕ, T₀ ≤ L →
    (n:ℝ)*(Real.log 2/4) ≤ ∑ p ∈ band L (8^n*L), Real.log p / (p:ℝ) := by
  obtain ⟨T₀,hT⟩ := SieveChebyshev.block
  refine ⟨T₀,?_⟩
  intro L n hL
  induction n with
  | zero => simp [band]
  | succ n ih =>
    have hh : L ≤ 8^n*L := Nat.le_mul_of_pos_left L (by positivity)
    have hu := add_le_add ih (hT _ (hL.trans hh))
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ',mul_assoc]
    simp only [band,Finset.sum_filter] at hu ⊢
    rw [Finset.sum_Ioc_consecutive _ hh (by omega)] at hu
    exact hu

theorem positive {k t : ℕ} (ht : 0 < t) : 0 < lower k t := by unfold lower; positivity

theorem mass_lower : ∃ T₀ : ℕ, ∀ L n t k : ℕ, T₀ ≤ L → 0 < n → 0 < t →
    8^n*L ≤ 2^(n*t) → lower k t ≤ mass (band L (2^(n*t))) k := by
  obtain ⟨T₀,hT⟩ := blocks
  refine ⟨T₀,?_⟩
  intro L n t k hL hn ht he
  have hh := hT L n hL
  rw [power,lower]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hg (p) (h : p ∈ band L (8^n*L)) :
      Real.log p / (p:ℝ) ≤ ((n:ℝ)*t * Real.log 2) * (1/(p:ℝ)) := by
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp h
    have hu := Real.log_le_log (Nat.cast_pos.mpr hp'.pos)
      (Nat.cast_le.mpr ((Finset.mem_Ioc.mp hi).2.trans he))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul] at hu
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)
  have hi := hh.trans (Finset.sum_le_sum hg)
  rw [← Finset.mul_sum] at hi
  have hs : band L (8^n*L) ⊆ band L (2^(n*t)) :=
    fun _ h => Finset.mem_filter.mpr ⟨Finset.Ioc_subset_Ioc le_rfl he (Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hi)
    (by positivity : 0 < (n:ℝ)*t * Real.log 2)
  field_simp

end BPSW.BoxMass

#check @BPSW.BoxMass.blocks
#check @BPSW.BoxMass.positive
#check @BPSW.BoxMass.mass_lower
#print axioms BPSW.BoxMass.blocks
#print axioms BPSW.BoxMass.positive
#print axioms BPSW.BoxMass.mass_lower
