import BPSW.CutoffAverage

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffAverage

namespace BPSW.CutoffMarkov

variable {D L Q R n A : ℕ} {S : Finset (Grid D L)}

def cheap (A Q n : ℕ) (x : Grid D L) : Prop :=
  (A:ℝ) * cost Q x ≤ n * Real.log 2

theorem cost_eq {x y : Grid D L} {i : Fin D} (hy : ∀ j, j ≠ i → y j = x j)
    (he : ∀ m, m ∣ Q → (m ∣ res (x i) ↔ m ∣ res (y i))) :
    cost Q y = cost Q x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    have hh : Nat.gcd (res (y i)) Q = Nat.gcd (res (x i)) Q := by
      apply Nat.dvd_antisymm
      · have hd := Nat.gcd_dvd_right (res (y i)) Q
        exact Nat.dvd_gcd ((he _ hd).mpr (Nat.gcd_dvd_left _ _)) hd
      have hd := Nat.gcd_dvd_right (res (x i)) Q
      exact Nat.dvd_gcd ((he _ hd).mp (Nat.gcd_dvd_left _ _)) hd
    rw [hh]
  rw [hy _ hj]

theorem stable (hs : Stable Q S) (A n : ℕ) :
    Stable Q (S.filter (cheap A Q n)) := by
  intro i x hx y hy he
  obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs i x hx y hy he, ?_⟩
  rw [cheap,cost_eq hy he]
  exact hh

theorem integer (hq : 0 < Q) {x : Grid D L} (h : cheap A Q n x) :
    (∏ i, Nat.gcd (res (x i)) Q)^A ≤ 2^n := by
  have hp (i : Fin D) : 0 < Nat.gcd (res (x i)) Q := Nat.gcd_pos_of_pos_right _ hq
  have hh : 0 < ∏ i, (Nat.gcd (res (x i)) Q:ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hp i)
  have he : (∏ i, (Nat.gcd (res (x i)) Q:ℝ))^A ≤ (2:ℝ)^n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hp i)).ne')]
    exact h
  exact_mod_cast he

theorem half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

variable [NeZero L]

theorem keep (hl : 1 < L) (hQ : Q ∣ L) (h : ∀ p ∈ Q.primeFactors, p ≤ 2^n)
    (hn : 0 < n) (hr : 0 < R) (S : Finset (Grid D L)) {τ : ℝ}
    (hs : 96 * (A:ℝ) * D ≤ τ * R) :
    (S.card:ℝ) - Fintype.card (Grid D L) * τ ≤
      ((S.filter (cheap A Q (n*R))).card:ℝ) := by
  let T := S.filter fun x => ¬ cheap A Q (n*R) x
  let F : ℝ := Fintype.card (Grid D L)
  have hp := Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)
  have hsum : (T.card:ℝ) * ((n:ℝ)*R/2) ≤ F*τ*((n:ℝ)*R/2) := by
    calc
      _ = ∑ _x ∈ T, (n:ℝ)*R/2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, (A:ℝ)*cost Q x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hb := (Finset.mem_filter.mp hx).2
        unfold cheap at hb
        have hbad := not_le.mp hb
        rw [Nat.cast_mul] at hbad
        exact le_trans (by linarith only [mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ (n:ℝ)*R)] : (n:ℝ)*R/2 ≤ n*R*Real.log 2) hbad.le
      _ ≤ ∑ x : Grid D L, (A:ℝ)*cost Q x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (nonneg hp x))
      _ ≤ (A:ℝ)*(F*(48*D*(n:ℝ))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (upper hl hQ h) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hf : 0 ≤ F := Nat.cast_nonneg _
        linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ F*n)]
  have he := le_of_mul_le_mul_right hsum (by positivity)
  have hc : ((S.filter (cheap A Q (n*R))).card:ℝ) + T.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (cheap A Q (n*R))
  change (S.card:ℝ) - F*τ ≤ _
  linarith only [he,hc]

end BPSW.CutoffMarkov

#check @BPSW.CutoffMarkov.cost_eq
#check @BPSW.CutoffMarkov.stable
#check @BPSW.CutoffMarkov.integer
#check @BPSW.CutoffMarkov.half
#check @BPSW.CutoffMarkov.keep
#print axioms BPSW.CutoffMarkov.cost_eq
#print axioms BPSW.CutoffMarkov.stable
#print axioms BPSW.CutoffMarkov.integer
#print axioms BPSW.CutoffMarkov.half
#print axioms BPSW.CutoffMarkov.keep
