import BPSW.TestForcing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.TestCollision

variable {τ α β : Type*}

private theorem sum_sq_bound {δ : Type*} (S : Finset δ) (f : δ → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f

/-- Two applications of Cauchy bound the total incidence by the weighted
number of ordered pairs sharing a record on a test tuple. -/
theorem cauchy_records (T : Finset τ) (Ω : Finset α) (w : α → ℝ) (E : τ → Finset α)
    (hE : ∀ t ∈ T, E t ⊆ Ω) (r : τ → α → β) (R : τ → Finset β)
    (hR : ∀ t ∈ T, ∀ a ∈ E t, r t a ∈ R t)
    (K : ℝ) (hK : ∀ t ∈ T, ((R t).card : ℝ) ≤ K) :
    (∑ t ∈ T, ∑ a ∈ E t, w a) ^ 2 ≤
      (T.card : ℝ) * K * (∑ a ∈ Ω, ∑ b ∈ Ω, w a * w b *
        ((T.filter (fun t => a ∈ E t ∧ b ∈ E t ∧ r t a = r t b)).card : ℝ)) := by
  let fiber (t : τ) (c : β) : ℝ := ∑ a ∈ (E t).filter (fun a => r t a = c), w a
  have hTotal (t : τ) (ht : t ∈ T) : (∑ c ∈ R t, fiber t c) = ∑ a ∈ E t, w a :=
    Finset.sum_fiberwise_of_maps_to (hR t ht) w
  have hEach (t : τ) (ht : t ∈ T) :
      (∑ a ∈ E t, w a) ^ 2 ≤ K * ∑ c ∈ R t, (fiber t c) ^ 2 := by
    rw [← hTotal t ht]
    exact (sum_sq_bound (R t) (fiber t)).trans
      (mul_le_mul_of_nonneg_right (hK t ht) (Finset.sum_nonneg fun c _ => sq_nonneg (fiber t c)))
  have hCauchy :
      (∑ t ∈ T, ∑ a ∈ E t, w a) ^ 2 ≤
        (T.card : ℝ) * K * (∑ t ∈ T, ∑ c ∈ R t, (fiber t c) ^ 2) := by
    calc
      _ ≤ (T.card : ℝ) * ∑ t ∈ T, (∑ a ∈ E t, w a) ^ 2 :=
        sum_sq_bound T (fun t => ∑ a ∈ E t, w a)
      _ ≤ (T.card : ℝ) * ∑ t ∈ T, K * ∑ c ∈ R t, (fiber t c) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEach) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  have hSwap (t : τ) (ht : t ∈ T) :
      (∑ c ∈ R t, (fiber t c) ^ 2) =
        ∑ a ∈ Ω, ∑ b ∈ Ω, if a ∈ E t ∧ b ∈ E t ∧ r t a = r t b then w a * w b else 0 := by
    let u (c : β) (a : α) : ℝ := if a ∈ E t ∧ r t a = c then w a else 0
    have hu (c : β) : fiber t c = ∑ a ∈ Ω, u c a := by
      have hFilter : Ω.filter (fun a => a ∈ E t ∧ r t a = c) =
          (E t).filter (fun a => r t a = c) := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hE t ht h.1, h⟩⟩
      unfold fiber u
      rw [← Finset.sum_filter, hFilter]
    have hPair (a b : α) : (∑ c ∈ R t, u c a * u c b) =
        if a ∈ E t ∧ b ∈ E t ∧ r t a = r t b then w a * w b else 0 := by
      by_cases h : a ∈ E t ∧ b ∈ E t ∧ r t a = r t b
      · rw [if_pos h]
        obtain ⟨ha, hb, heq⟩ := h
        rw [Finset.sum_eq_single (r t a)]
        · simp [u, ha, hb, heq]
        · intro c _ hne
          simp [u, Ne.symm hne]
        · intro hnot
          exact (hnot (hR t ht a ha)).elim
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro c _
        by_cases ha : a ∈ E t ∧ r t a = c
        · have hb : ¬ (b ∈ E t ∧ r t b = c) :=
            fun hb => h ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩
          simp [u, hb]
        · simp [u, ha]
    calc
      _ = ∑ c ∈ R t, ∑ a ∈ Ω, ∑ b ∈ Ω, u c a * u c b := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hu, pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      _ = ∑ a ∈ Ω, ∑ b ∈ Ω, ∑ c ∈ R t, u c a * u c b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hPair a b
  have hExpand :
      (∑ t ∈ T, ∑ c ∈ R t, (fiber t c) ^ 2) =
        ∑ a ∈ Ω, ∑ b ∈ Ω, w a * w b *
          ((T.filter (fun t => a ∈ E t ∧ b ∈ E t ∧ r t a = r t b)).card : ℝ) := by
    let v (t : τ) (a b : α) : ℝ :=
      if a ∈ E t ∧ b ∈ E t ∧ r t a = r t b then w a * w b else 0
    calc
      _ = ∑ t ∈ T, ∑ a ∈ Ω, ∑ b ∈ Ω, v t a b := Finset.sum_congr rfl hSwap
      _ = ∑ a ∈ Ω, ∑ b ∈ Ω, ∑ t ∈ T, v t a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        unfold v
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hExpand]
  exact hCauchy

end BPSW.TestCollision

#check @BPSW.TestCollision.cauchy_records
#print axioms BPSW.TestCollision.cauchy_records
