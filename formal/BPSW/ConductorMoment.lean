import BPSW.ConductorGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false
open scoped BigOperators Classical ComplexConjugate
open BPSW.MasterDiagonal

namespace BPSW.ConductorMoment

variable {α ι : Type*} [Fintype ι]

theorem tuple_sum_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x) (j : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ u : Fin j → ι, w (integerTupleProduct b u)) ≤
      (j.factorial : ℝ) * ∑ n ∈ Finset.range (x ^ j + 1), w n := by
  let U := (Finset.univ : Finset (Fin j → ι))
  let p : (Fin j → ι) → ℕ := integerTupleProduct b
  have maps (u) (_ : u ∈ U) : p u ∈ Finset.range (x ^ j + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∏ _k : Fin j, x := Finset.prod_le_prod' (fun k _ => hx (u k))
      _ = _ := by simp
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun u => w (p u)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let V := U.filter (fun u => p u = n)
  have size : V.card ≤ j.factorial := by
    rcases V.eq_empty_or_nonempty with hv | ⟨u, hu⟩
    · simp [hv]
    refine le_trans (Finset.card_le_card ?_) (card_diagonalFiber_le_factorial b hinj hp u)
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm⟩
  calc
    _ = ∑ _u ∈ V, w n :=
      Finset.sum_congr rfl fun _ h => congrArg w (Finset.mem_filter.mp h).2
    _ = (V.card : ℝ) * w n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (hw _)

private theorem cauchy {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i, g i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, g i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) g

private theorem phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

/-- A common twist may depend on the prime but is the same for every row.
The power expansion is over ordered tuples, including repetitions. -/
theorem amplify (b : ι → ℕ) (S : Finset α) (f : α → ℕ →* ℂ)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖) :
    ∃ c : α → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧
      ((S.card : ℝ) * H ^ j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ j *
        ∑ u : Fin j → ι, ‖∑ a ∈ S, c a * f a (integerTupleProduct b u)‖ ^ 2 := by
  let z (a : α) := (∑ i, t i * f a (b i)) ^ j
  let w (u : Fin j → ι) := ∏ k, t (u k)
  choose c hc he using fun a => phase (z a)
  refine ⟨c, hc, ?_⟩
  let g (u : Fin j → ι) := ∑ a ∈ S, c a * f a (integerTupleProduct b u)
  have expand (a : α) :
      z a = ∑ u : Fin j → ι, w u * f a (integerTupleProduct b u) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, w, integerTupleProduct, map_prod] using
      Fintype.prod_sum (fun (_ : Fin j) i => t i * f a (b i))
  have eq : (↑(∑ a ∈ S, ‖z a‖) : ℂ) = ∑ u, w u * g u := by
    rw [Complex.ofReal_sum]
    simp_rw [← he, expand, g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h : (S.card : ℝ) * H ^ j ≤ ∑ u, ‖g u‖ := by
    calc
      _ ≤ ∑ a ∈ S, ‖z a‖ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro a ha
        unfold z
        rw [norm_pow]
        exact pow_le_pow_left₀ hH (hlarge a ha) _
      _ = ‖∑ u, w u * g u‖ := by
        rw [← eq, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ ∑ u, ‖w u * g u‖ := norm_sum_le _ _
      _ = _ := by simp [w, norm_prod, ht]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using cauchy (fun u => ‖g u‖)

/-- The diagonal and off-diagonal terms are retained separately. -/
theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset α) (f : α → ℕ →* ℂ) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (j : ℕ) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖)
    (hf : ∀ a ∈ S, ∀ n : ℕ, ‖f a n‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ d ∈ S, a ≠ d →
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ D) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤
      (Fintype.card ι : ℝ) ^ j * j.factorial * (↑(x ^ j + 1 : ℕ) + S.card * D) := by
  obtain ⟨c, hc, h⟩ := amplify b S f t ht j hH hlarge
  have he := ConductorGram.energy_le S (Finset.range (x ^ j + 1)) (fun a n => f a n)
    c hD (fun a _ => hc a) (fun a ha n _ => hf a ha n) hpair
  rw [Finset.card_range] at he
  have hu := tuple_sum_le b hinj hp hx j
    (fun n => ‖∑ a ∈ S, c a * f a n‖ ^ 2) (fun _ => sq_nonneg _)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((S.card : ℝ) * H ^ j) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg j.factorial)) (by positivity)
    _ = _ := by ring

end BPSW.ConductorMoment

#check @BPSW.ConductorMoment.tuple_sum_le
#check @BPSW.ConductorMoment.amplify
#check @BPSW.ConductorMoment.count_le
#print axioms BPSW.ConductorMoment.tuple_sum_le
#print axioms BPSW.ConductorMoment.amplify
#print axioms BPSW.ConductorMoment.count_le
