import BPSW.SieveGram

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical

namespace BPSW.SieveCut

variable {α : Type*} {S : Finset α} {A B I J : Finset ℕ}
    {x y : α → ℕ → ℂ} {e g : ℕ → ℝ}

/-- The square mean charge is additive under partitions of the support. -/
def Charge (S : Finset α) (I : Finset ℕ) (x : α → ℕ → ℂ) (e : ℕ → ℝ) : Prop :=
  (∀ n ∈ I, 0 ≤ e n) ∧ ∀ A ⊆ I, (∑ i ∈ S, ‖∑ m ∈ A, x i m‖^2) ≤ ∑ m ∈ A, e m

private theorem rectangle (hx : Charge S I x e) (hy : Charge S J y g)
    (hA : A ⊆ I) (hB : B ⊆ J) :
    2 * ∑ i ∈ S, ‖(∑ m ∈ A, x i m) * ∑ n ∈ B, y i n‖ ≤
      (∑ m ∈ A, e m) + ∑ n ∈ B, g n := by
  refine le_trans ?_ (add_le_add (hx.2 A hA) (hy.2 B hB))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖∑ m ∈ A, x i m‖ - ‖∑ n ∈ B, y i n‖)]

noncomputable def cut (u v : ℕ → ℂ) (A B : Finset ℕ) (t : ℕ) : ℂ :=
  ∑ m ∈ A, ∑ n ∈ B, if m*n ≤ t then u m * v n else 0

private theorem split_cut (u v : ℕ → ℂ) (A B : Finset ℕ) (t c : ℕ) :
    cut u v A B t =
      ((∑ m ∈ A with m ≤ c, u m) * ∑ n ∈ B with c*n ≤ t, v n) +
      cut u v (A.filter fun m => c < m) (B.filter fun n => c*n ≤ t) t +
      cut u v (A.filter fun m => m ≤ c) (B.filter fun n => t < c*n) t := by
  have ha (m : ℕ) :
      (∑ n ∈ B, if m*n ≤ t then u m * v n else 0) =
      (if m ≤ c then u m * ∑ n ∈ B with c*n ≤ t, v n else 0) +
      (if c < m then ∑ n ∈ B with c*n ≤ t, if m*n ≤ t then u m * v n else 0 else 0) +
      (if m ≤ c then ∑ n ∈ B with t < c*n, if m*n ≤ t then u m * v n else 0 else 0) := by
    rcases le_or_gt m c with h|h
    · rw [if_pos h, if_neg (not_lt.mpr h), if_pos h, add_zero, Finset.mul_sum,
        Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases le_or_gt (c*n) t with l|l
      · rw [if_pos ((Nat.mul_le_mul_right n h).trans l), if_pos l, if_neg (not_lt.mpr l), add_zero]
      · rw [if_neg (not_le.mpr l), if_pos l, zero_add]
    · rw [if_neg (not_le.mpr h), if_pos h, if_neg (not_le.mpr h), zero_add, add_zero,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases l : c*n ≤ t
      · rw [if_pos l]
      · rw [if_neg l, if_neg (fun h' => l ((Nat.mul_le_mul_right n h.le).trans h'))]
  unfold cut
  rw [Finset.sum_congr rfl (fun m _ => ha m), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_mul]

/-- Only one factor of the binary depth is paid, including for sparse sets. -/
theorem hyperbola (hx : Charge S I x e) (hy : Charge S J y g) (t k a : ℕ)
    (hA : A ⊆ I) (hB : B ⊆ J) (hlen : ∀ m ∈ A, a < m ∧ m ≤ a + 2^k) :
    2 * ∑ i ∈ S, ‖cut (x i) (y i) A B t‖ ≤
      ((k:ℝ)+1) * ((∑ m ∈ A, e m) + ∑ n ∈ B, g n) := by
  induction k generalizing A B a with
  | zero =>
    let C := B.filter (fun n => (a+1)*n ≤ t)
    have hC : C ⊆ B := Finset.filter_subset _ _
    have h (i : α) : cut (x i) (y i) A B t =
        (∑ m ∈ A, x i m) * ∑ n ∈ C, y i n := by
      unfold cut
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hl,hu⟩ := hlen m hm
      rw [pow_zero] at hu
      rw [show m = a+1 by omega, Finset.mul_sum]
      unfold C
      rw [Finset.sum_filter]
    simp only [h, Nat.cast_zero, zero_add, one_mul]
    exact (rectangle hx hy hA (hC.trans hB)).trans (add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg hC (fun n hn _ => hy.1 n (hB hn))))
  | succ k ih =>
    let c := a + 2^k
    let L := A.filter fun m => m ≤ c
    let R := A.filter fun m => c < m
    let C := B.filter fun n => c*n ≤ t
    let D := B.filter fun n => t < c*n
    have hL : L ⊆ A := Finset.filter_subset _ _
    have hR : R ⊆ A := Finset.filter_subset _ _
    have hC : C ⊆ B := Finset.filter_subset _ _
    have hD : D ⊆ B := Finset.filter_subset _ _
    have h1 := ih c (hR.trans hA) (hC.trans hB) (by
      intro m hm
      refine ⟨(Finset.mem_filter.mp hm).2, ?_⟩
      have hh := (hlen m (hR hm)).2
      rw [pow_succ] at hh
      unfold c
      omega)
    have h2 := ih a (hL.trans hA) (hD.trans hB)
      (fun m hm => ⟨(hlen m (hL hm)).1,(Finset.mem_filter.mp hm).2⟩)
    have h0 := (rectangle hx hy (hL.trans hA) (hC.trans hB)).trans (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hL (fun m hm _ => hx.1 m (hA hm)))
      (Finset.sum_le_sum_of_subset_of_nonneg hC (fun n hn _ => hy.1 n (hB hn))))
    have h3 : (∑ m ∈ L, e m) + (∑ m ∈ R, e m) = ∑ m ∈ A, e m := by
      simpa only [L,R,not_le] using Finset.sum_filter_add_sum_filter_not A (fun m => m ≤ c) e
    have h4 : (∑ n ∈ C, g n) + (∑ n ∈ D, g n) = ∑ n ∈ B, g n := by
      simpa only [C,D,not_le] using Finset.sum_filter_add_sum_filter_not B (fun n => c*n ≤ t) g
    have hh (i : α) : ‖cut (x i) (y i) A B t‖ ≤
        ‖(∑ m ∈ L, x i m) * ∑ n ∈ C, y i n‖ +
        ‖cut (x i) (y i) R C t‖ + ‖cut (x i) (y i) L D t‖ := by
      rw [split_cut _ _ A B t c]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := S) (fun i _ => hh i))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Nat.cast_succ]
    rw [← h3, ← h4] at h0 ⊢
    linarith only [h0,h1,h2]

end BPSW.SieveCut

#check @BPSW.SieveCut.hyperbola
#print axioms BPSW.SieveCut.hyperbola
