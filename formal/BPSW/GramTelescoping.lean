import BPSW.GramStep
import BPSW.ArcSmooth
import Mathlib.Tactic.LinearCombination

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.GramTelescoping

private theorem residual {A B : ℕ} (hAB : A+1 ≤ B) (z w : ℕ → ℂ) (v : ℕ → ℝ)
    (hz : ∀ n ∈ Finset.Ioc A B, ‖z n‖ ≤ 1)
    (hstep : ∀ n ∈ Finset.Ioc A B, z n = (z (n+1)-z n)*w n)
    (hvar : ∀ n ∈ Finset.Ioc A B, n < B → ‖w n-w (n+1)‖ ≤ v (n+1)-v n) :
    ‖(∑ n ∈ Finset.Ioc A B, z n) - z (B+1)*w B + z (A+1)*w (A+1)‖ ≤ v B - v (A+1) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have hset : Finset.Ioc A (A+1) = {A+1} := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hset, Finset.sum_singleton]
    have hzero : z (A+1) - z (A+1+1)*w (A+1) + z (A+1)*w (A+1) = 0 := by
      linear_combination hstep (A+1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, le_rfl⟩)
    simp [hzero]
  | succ B hAB ih =>
    have hsub : Finset.Ioc A B ⊆ Finset.Ioc A (B+1) := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Ioc.mpr ⟨hlo, hhi.trans (Nat.le_succ _)⟩
    have hlast : B+1 ∈ Finset.Ioc A (B+1) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
    have hprev : B ∈ Finset.Ioc A (B+1) := Finset.mem_Ioc.mpr ⟨by omega, Nat.le_succ _⟩
    have hi := ih (fun n hn => hz n (hsub hn)) (fun n hn => hstep n (hsub hn))
      (fun n hn hlt => hvar n (hsub hn) (hlt.trans (Nat.lt_succ_self _)))
    have hd : ‖z (B+1)*(w B-w (B+1))‖ ≤ v (B+1)-v B := calc
      _ = ‖z (B+1)‖ * ‖w B-w (B+1)‖ := norm_mul _ _
      _ ≤ 1 * ‖w B-w (B+1)‖ := mul_le_mul_of_nonneg_right (hz _ hlast) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hvar B hprev (Nat.lt_succ_self _)
    have he :
        (∑ n ∈ Finset.Ioc A (B+1), z n) - z (B+1+1)*w (B+1) + z (A+1)*w (A+1) =
          ((∑ n ∈ Finset.Ioc A B, z n) - z (B+1)*w B + z (A+1)*w (A+1)) +
            z (B+1)*(w B-w (B+1)) := by
      rw [Finset.sum_Ioc_succ_top (show A ≤ B by omega)]
      linear_combination hstep (B+1) hlast
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hi hd).trans_eq (by ring))

theorem bound {A B : ℕ} {δ : ℝ} (z : ℕ → ℂ) (t : ℕ → ℝ) (hδ : 0 < δ)
    (hz : ∀ n ∈ Finset.Ioc A B, ‖z n‖ ≤ 1)
    (hphase : ∀ n ∈ Finset.Ioc A B, z (n+1) = z n * ArcNode.e (t n))
    (ht : ∀ n ∈ Finset.Ioc A B, δ ≤ t n ∧ t n ≤ 1/2)
    (hanti : AntitoneOn t (↑(Finset.Ioc A B) : Set ℕ)) :
    ‖∑ n ∈ Finset.Ioc A B, z n‖ ≤ 2/δ := by
  by_cases hAB : A < B
  · let w (n : ℕ) := GramStep.a (t n)
    let v (n : ℕ) : ℝ := 1/(2*t n)
    have hp (n : ℕ) (hn : n ∈ Finset.Ioc A B) : 0 < t n := hδ.trans_le (ht n hn).1
    have hstep (n : ℕ) (hn : n ∈ Finset.Ioc A B) : z n = (z (n+1)-z n)*w n := by
      have ht₀ := hp n hn
      have hd : 4*t n ≤ ‖ArcNode.e (t n)-1‖ := by
        have hθ : |t n| ≤ 1/2 := by simpa only [abs_of_pos ht₀] using (ht n hn).2
        simpa only [abs_of_pos ht₀] using GramStep.distance hθ
      have hne := norm_pos_iff.mp ((mul_pos (by norm_num) ht₀).trans_le hd)
      calc
        z n = z n*((ArcNode.e (t n)-1)*(ArcNode.e (t n)-1)⁻¹) := by
          rw [mul_inv_cancel₀ hne, mul_one]
        _ = _ := by unfold w GramStep.a; rw [hphase n hn]; ring
    have hvar (n : ℕ) (hn : n ∈ Finset.Ioc A B) (hlt : n < B) :
        ‖w n-w (n+1)‖ ≤ v (n+1)-v n := by
      have hn' : n+1 ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr
        ⟨(Finset.mem_Ioc.mp hn).1.trans (Nat.lt_succ_self _), hlt⟩
      rw [norm_sub_rev]
      exact GramStep.difference (hp _ hn') (hanti hn hn' (Nat.le_succ n)) (ht n hn).2
    have hfirst : A+1 ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, hAB⟩
    have hlast : B ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩
    have hz' : ‖z (B+1)‖ ≤ 1 := by
      rw [hphase B hlast, norm_mul, ArcSmooth.norm_e, mul_one]
      exact hz B hlast
    have hEnd (i : ℕ) (hi : ‖z i‖ ≤ 1) (n : ℕ) (hn : n ∈ Finset.Ioc A B) :
        ‖z i*w n‖ ≤ 1/(4*δ) := calc
      _ ≤ 1*‖w n‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      _ ≤ 1/(4*t n) := by rw [one_mul]; exact GramStep.norm_a (hp n hn) (ht n hn).2
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (ht n hn).1 (by norm_num))
    have hR : v B-v (A+1) ≤ 1/(2*δ) := calc
      _ ≤ v B := sub_le_self _ (by dsimp [v]; have := hp _ hfirst; positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (ht _ hlast).1 (by norm_num))
    let S := ∑ n ∈ Finset.Ioc A B, z n
    let R := S - z (B+1)*w B + z (A+1)*w (A+1)
    have hR' : ‖R‖ ≤ 1/(2*δ) := (residual hAB z w v hz hstep hvar).trans hR
    change ‖S‖ ≤ _
    calc
      ‖S‖ = ‖R + z (B+1)*w B - z (A+1)*w (A+1)‖ := by
        congr 1
        unfold R
        ring
      _ ≤ ‖R + z (B+1)*w B‖ + ‖z (A+1)*w (A+1)‖ := norm_sub_le _ _
      _ ≤ (‖R‖ + ‖z (B+1)*w B‖) + ‖z (A+1)*w (A+1)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1/(2*δ) + 1/(4*δ) + 1/(4*δ) :=
        add_le_add (add_le_add hR' (hEnd _ hz' _ hlast)) (hEnd _ (hz _ hfirst) _ hfirst)
      _ = 1/δ := by
        rw [mul_comm (2:ℝ) δ, mul_comm (4:ℝ) δ, div_mul_eq_div_div, div_mul_eq_div_div]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hδ.le
  · have hEmpty : Finset.Ioc A B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hAB ((Finset.mem_Ioc.mp hn).1.trans_le (Finset.mem_Ioc.mp hn).2)
    rw [hEmpty, Finset.sum_empty, norm_zero]
    positivity

end BPSW.GramTelescoping

#check @BPSW.GramTelescoping.bound
#print axioms BPSW.GramTelescoping.bound