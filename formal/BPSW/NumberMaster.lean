import BPSW.CleanMaster
import Mathlib.Data.Nat.Choose.Sum

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators

namespace BPSW.NumberMaster

/-- The selected inverse rate leaves a strict margin in the lower field. -/
theorem lower {k b s N Q Y a : ℕ} (hb : 0 < b) (hs : 0 < s) (hQ : 0 < Q)
    (h : 64*Y*N ≤ Q*(4000*b*s)^a) :
    (Y : ℝ) * (1/(↑(4000*b*s : ℕ) : ℝ))^a * (↑(N-1 : ℕ) : ℝ) <
      (1/10 - (↑((4*b*k)*s : ℕ) : ℝ) * (1/(↑(4000*b*s : ℕ) : ℝ)) /
        (↑(k+1 : ℕ) : ℝ)) * (Q : ℝ) := by
  let L : ℕ := 4000*b*s
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L]; positivity)
  have hmass : 64*(Y : ℝ)*N ≤ (Q : ℝ)*(L : ℝ)^a := by
    dsimp [L]
    exact_mod_cast h
  have hleft : (Y : ℝ)*(1/(L : ℝ))^a*(↑(N-1 : ℕ) : ℝ) ≤ (Q : ℝ)/64 := by
    calc
      _ ≤ (Y : ℝ)*(1/(L : ℝ))^a*(N : ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ = ((64*(Y : ℝ)*N)/(L : ℝ)^a)/64 := by
        rw [div_pow]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_iff₀ (pow_pos hL _)).mpr hmass) (by norm_num)
  have he :
      (↑((4*b*k)*s : ℕ) : ℝ)*(1/(L : ℝ))/(↑(k+1 : ℕ) : ℝ) =
        (k : ℝ)/(1000*((k : ℝ)+1)) := by
    dsimp [L]
    push_cast
    field_simp [hb₀.ne', hs₀.ne']
    ring
  have hsmall : (k : ℝ)/(1000*((k : ℝ)+1)) ≤ 1/1000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hgap : (1/64 : ℝ) <
      1/10 - (↑((4*b*k)*s : ℕ) : ℝ)*(1/(L : ℝ))/(↑(k+1 : ℕ) : ℝ) := by
    rw [he]
    linarith
  calc
    _ ≤ (Q : ℝ)/64 := hleft
    _ = (1/64 : ℝ)*(Q : ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right hgap (Nat.cast_pos.mpr hQ : (0 : ℝ) < Q)

theorem hbin {K : ℕ} (hK : 0 < K) :
    (∑ i ∈ Finset.range (K+1), (2*K).choose i) < 2^(2*K) := by
  have hs : Finset.range (K+1) ⊆ Finset.range (2*K) :=
    Finset.range_mono (by omega)
  calc
    _ ≤ ∑ i ∈ Finset.range (2*K), (2*K).choose i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ < ∑ i ∈ Finset.range (2*K+1), (2*K).choose i := by
      rw [Finset.sum_range_succ, Nat.choose_self]
      exact Nat.lt_succ_self _
    _ = _ := Nat.sum_range_choose (2*K)

theorem need (K h : ℕ) :
    (2*K)^h * 2^(2*K) ≤ (2*K-K)^h * (2^h * 2^(2*K)) := by
  rw [show 2*K-K = K by omega, mul_pow]
  exact le_of_eq (by ring)

theorem count {L : ℕ} (hL : 0 < L) (K : ℕ) :
    (K : ℝ)+1 ≤ (1/(L : ℝ)) * ((↑((K+1)*L : ℕ) : ℝ)+1) := by
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have he : (1/(L : ℝ)) * ((↑((K+1)*L : ℕ) : ℝ)+1) = ((K : ℝ)+1) + 1/(L : ℝ) := by
    push_cast
    field_simp [hL₀.ne']
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

end BPSW.NumberMaster

#check @BPSW.NumberMaster.lower
#check @BPSW.NumberMaster.hbin
#check @BPSW.NumberMaster.need
#check @BPSW.NumberMaster.count
#print axioms BPSW.NumberMaster.lower
#print axioms BPSW.NumberMaster.hbin
#print axioms BPSW.NumberMaster.need
#print axioms BPSW.NumberMaster.count
