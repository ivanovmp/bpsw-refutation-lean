import BPSW.PerronCost
import BPSW.PerronHeight
import BPSW.PerronHalf

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronEnvelope


open BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect

variable {b H y : ℕ} {w : ℕ → ℂ} {B : ℂ → ℂ} {c T : ℝ} {e : ℕ → ℝ}

structure Data (b H : ℕ) (c : ℝ) (w : ℕ → ℂ) (B : ℂ → ℂ) (e : ℕ → ℝ) : Prop where
  input : Input w B c
  mass_le : (∑' n, mass w c n) ≤ 6*(b:ℝ)
  pos : ∀ n, 0 ≤ e n
  weight : ∀ n ∈ Finset.Icc 1 (6*H), ‖w n‖ ≤ 4*(b:ℝ) + e n
  sum : (∑ n ∈ Finset.Icc 1 (6*H), e n) ≤ 20*H/(b:ℝ)^1000

theorem total (h : Data b H c w B e) (hc : 1 ≤ c) (hc' : c ≤ 2) (ht : 2*c ≤ T)
    (hy : point y ≤ 3*(H:ℝ)) (hex : Real.exp (c*Real.log (point y)) ≤ 32*(H:ℝ))
    (hlog : 4*(1+Real.log (2*(6*H)+2*y+2:ℕ)) ≤ 32*(b:ℝ)) :
    ‖vert (line B y) c T - (∑ n ∈ Finset.Icc 1 y, w n) * ((2:ℂ)*↑Real.pi)‖ ≤
      (26*(32*(H:ℝ))/T)*(6*b) + (4*(b:ℝ)*(104*(3*(H:ℝ))/T))*(32*b) +
      12*T*(20*H/(b:ℝ)^1000) := by
  let A := 26*(32*(H:ℝ))/T
  let J := 4*(b:ℝ)*(104*(3*(H:ℝ))/T)
  let S := Finset.Icc 1 (6*H)
  let g (n : ℕ) : ℝ := J*(1/|point y-n|) + 12*T*e n
  let f (n : ℕ) := if n ∈ S then g n else 0
  have hp : 0 < T := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hf : HasSum f (∑ n ∈ S, g n) := by
    have hh : HasSum f (∑ n ∈ S, f n) := hasSum_sum_of_ne_finset_zero fun _ hn => if_neg hn
    rwa [Finset.sum_congr rfl (fun n hn => show f n = g n from if_pos hn)] at hh
  have hs : (∑ n ∈ S, g n) ≤ J*(32*b)+12*T*(20*H/(b:ℝ)^1000) := by
    unfold g
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left ((PerronHalf.bound (6*H) y).trans hlog) hJ)
      (mul_le_mul_of_nonneg_left h.sum (by positivity))
  refine ((error h.input hc hp.le y).norm_le_of_bounded
    ((h.input.absolute.hasSum.mul_left A).add hf) ?_).trans ?_
  · intro n
    have hg : 0 ≤ f n := by
      have := h.pos n
      unfold f g
      split <;> positivity
    have hm : 0 ≤ A * mass w c n := by unfold mass; positivity
    rcases Nat.eq_zero_or_pos n with hz|hn
    · rw [hz,h.input.zero,zero_mul,norm_zero]
      exact add_nonneg (by unfold mass; positivity) (by rwa [← hz])
    by_cases hfar : (n:ℝ) < point y/2 ∨ 2*point y < n
    · refine (PerronCost.away hc ht hn hfar w).trans (le_add_of_le_of_nonneg ?_ hg)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hex (by norm_num)) hp.le) (by unfold mass; positivity)
    push Not at hfar
    have hle : n ≤ 6*H := by exact_mod_cast (show (n:ℝ) ≤ 6*H by linarith)
    have hns := Finset.mem_Icc.mpr ⟨show 1 ≤ n from hn,hle⟩
    obtain ⟨hd,hk⟩ := PerronCost.close hc hc' ht hn hfar.1 hfar.2
    refine le_add_of_nonneg_of_le hm ?_
    rw [norm_mul,show f n = g n from if_pos hns]
    refine (mul_le_mul_of_nonneg_right (h.weight _ hns) (norm_nonneg _)).trans ?_
    rw [add_mul,mul_comm (e n)]
    unfold g J
    rw [mul_assoc (4*(b:ℝ))]
    refine add_le_add (mul_le_mul_of_nonneg_left (hd.trans ?_) (by positivity))
      (mul_le_mul_of_nonneg_right hk (h.pos n))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num)) hp.le) (by positivity)
  · rw [add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h.mass_le hA) hs

end BPSW.PerronEnvelope

#check @BPSW.PerronEnvelope.total
#print axioms BPSW.PerronEnvelope.total
