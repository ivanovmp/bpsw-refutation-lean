import BPSW.GramProgression

set_option Elab.async false

open scoped BigOperators Classical ComplexConjugate

namespace BPSW.GramTransform

open GramProgression (phase)

variable {G : ℕ} [NeZero G]

noncomputable def ft (T : Finset ℕ) (u : ℕ → ℂ) (ξ : ZMod G) : ℂ :=
  ∑ c ∈ T, u c * phase ξ (c:ℤ)

private theorem phase_sub (ξ : ZMod G) (c e : ℤ) :
    phase ξ c * conj (phase ξ e) = phase ξ (c-e) := by
  unfold phase
  rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
    Int.cast_sub, mul_sub, sub_eq_add_neg]

private theorem char_sum {c e : ℕ} (hc : c < G) (he : e < G) :
    (∑ ξ : ZMod G, phase ξ ((c:ℤ)-e)) = if c = e then (G:ℂ) else 0 := by
  let p : ZMod G := (↑((c:ℤ)-(e:ℤ)) : ZMod G)
  have hz : p = 0 ↔ c = e := by
    dsimp only [p]
    simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    constructor
    · intro h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt he] using
        congrArg ZMod.val h
    · exact congrArg (fun n : ℕ => (n:ZMod G))
  have hfull := ArcOrtho.full p
  change (∑ ξ : ZMod G, phase ξ ((c:ℤ)-e))/(G:ℂ) = _ at hfull
  have hG : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  calc
    _ = ((∑ ξ : ZMod G, phase ξ ((c:ℤ)-e))/(G:ℂ))*(G:ℂ) := (div_mul_cancel₀ _ hG).symm
    _ = _ := by
      by_cases h : c = e
      · rw [hfull, if_pos (hz.mpr h), if_pos h, one_mul]
      · rw [hfull, if_neg (fun hp => h (hz.mp hp)), if_neg h, zero_mul]

private theorem expand (T : Finset ℕ) (u : ℕ → ℂ) (ξ : ZMod G) :
    (↑(‖ft T u ξ‖^2):ℂ) =
      ∑ c ∈ T, ∑ e ∈ T, (u c*conj (u e))*phase ξ ((c:ℤ)-e) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ft]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [← phase_sub]
  ring

theorem parseval (T : Finset ℕ) (hT : ∀ c ∈ T, c < G) (u : ℕ → ℂ) :
    (∑ ξ : ZMod G, ‖ft T u ξ‖^2) = (G:ℝ)*∑ c ∈ T, ‖u c‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  calc
    _ = ∑ c ∈ T, ∑ e ∈ T, ∑ ξ : ZMod G, (u c*conj (u e))*phase ξ ((c:ℤ)-e) := by
      simp_rw [expand]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ T, (G:ℂ)*(↑(‖u c‖^2):ℂ) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_eq_single_of_mem c hc]
      · rw [← Finset.mul_sum, char_sum (hT c hc) (hT c hc), if_pos rfl,
          Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
      · intro e he hne
        rw [← Finset.mul_sum, char_sum (hT c hc) (hT e he), if_neg hne.symm, mul_zero]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem bound {α : Type} (E : Finset α) (T : Finset ℕ) (hT : ∀ c ∈ T, c < G)
    (U : Finset (ZMod G)) (u : α → ℕ → ℂ) :
    (∑ ξ ∈ U, ∑ x ∈ E, ‖ft T (u x) ξ‖^2) ≤ (G:ℝ)*∑ x ∈ E, ∑ c ∈ T, ‖u x c‖^2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← parseval T hT (u x)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _ => sq_nonneg _)

end BPSW.GramTransform

#check @BPSW.GramTransform.ft
#print axioms BPSW.GramTransform.ft
#check @BPSW.GramTransform.parseval
#print axioms BPSW.GramTransform.parseval
#check @BPSW.GramTransform.bound
#print axioms BPSW.GramTransform.bound
