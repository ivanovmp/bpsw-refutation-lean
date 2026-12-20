import BPSW.NeutralSubsetFourier
import BPSW.SharedNeighbourStarter
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.JointTargetFourier

variable {ι κ G : Type*} [CommGroup G]

/-- The contribution of a single character to the count of pairs with
a specified product of labels. -/
noncomputable def targetFourierTerm (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (χ : AddChar (Additive G) ℂ) : ℂ :=
  χ (Additive.ofMul target⁻¹) * (∑ s ∈ S, χ (Additive.ofMul (g s))) *
    (∑ u ∈ T, χ (Additive.ofMul (h u)))

/-- The pairs are counted with their indices, so equal labels at different
indices retain their multiplicity. -/
noncomputable def targetPairCount (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) : ℕ :=
  ((S.product T).filter fun p => g p.1 * h p.2 = target).card

variable [Fintype G]

/-- Character orthogonality turns the weighted sum of the two Fourier
coefficients into the exact number of pairs with the specified target. -/
theorem sum_target_fourier_eq_pair_count (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) :
    (∑ χ : AddChar (Additive G) ℂ, targetFourierTerm S T g h target χ) =
      (Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ) := by
  let f (χ : AddChar (Additive G) ℂ) (s : ι) (u : κ) :=
    χ (Additive.ofMul (target⁻¹ * g s * h u))
  have hExpand (χ : AddChar (Additive G) ℂ) :
      targetFourierTerm S T g h target χ = ∑ s ∈ S, ∑ u ∈ T, f χ s u := by
    calc
      _ = (∑ s ∈ S, χ (Additive.ofMul target⁻¹) * χ (Additive.ofMul (g s))) *
          (∑ u ∈ T, χ (Additive.ofMul (h u))) := by
        unfold targetFourierTerm
        rw [← Finset.mul_sum]
      _ = ∑ s ∈ S, (χ (Additive.ofMul target⁻¹) * χ (Additive.ofMul (g s))) *
          (∑ u ∈ T, χ (Additive.ofMul (h u))) := Finset.sum_mul _ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        change χ (Additive.ofMul target⁻¹) * χ (Additive.ofMul (g s)) * χ (Additive.ofMul (h u)) =
          χ ((Additive.ofMul target⁻¹ + Additive.ofMul (g s)) + Additive.ofMul (h u))
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have hHit (s : ι) (u : κ) :
      Additive.ofMul (target⁻¹ * g s * h u) = 0 ↔ g s * h u = target := by
    change target⁻¹ * g s * h u = 1 ↔ g s * h u = target
    rw [mul_assoc, inv_mul_eq_one, eq_comm]
  calc
    _ = ∑ χ : AddChar (Additive G) ℂ, ∑ s ∈ S, ∑ u ∈ T, f χ s u :=
      Finset.sum_congr rfl (fun χ _ => hExpand χ)
    _ = ∑ s ∈ S, ∑ u ∈ T, ∑ χ : AddChar (Additive G) ℂ, f χ s u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ s ∈ S, ∑ u ∈ T, if g s * h u = target then (Fintype.card G : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro u _
      simp only [f, AddChar.sum_apply_eq_ite, hHit,
        Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
    _ = ∑ p ∈ S.product T, if g p.1 * h p.2 = target then (Fintype.card G : ℂ) else 0 :=
      (Finset.sum_product' S T (fun s u => if g s * h u = target then (Fintype.card G : ℂ) else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, targetPairCount, mul_comm]

omit [Fintype G] in
private theorem target_pair_count_pos_iff (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) :
    0 < targetPairCount S T g h target ↔ ∃ s ∈ S, ∃ u ∈ T, g s * h u = target := by
  unfold targetPairCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨s, u⟩, hmem⟩
    obtain ⟨hProd, hEq⟩ := Finset.mem_filter.mp hmem
    exact ⟨s, (Finset.mem_product.mp hProd).1, u, (Finset.mem_product.mp hProd).2, hEq⟩
  · rintro ⟨s, hs, u, hu, hEq⟩
    exact ⟨(s, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hu⟩, hEq⟩⟩

/-- The norm of the partial Fourier sum is bounded by the exact target
count times the group order and the sum of the omitted amplitudes. -/
theorem norm_partial_fourier_le_count_add_complement (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (Low : Finset (AddChar (Additive G) ℂ)) :
    ‖∑ χ ∈ Low, targetFourierTerm S T g h target χ‖ ≤
      (Fintype.card G : ℝ) * (targetPairCount S T g h target : ℝ) +
        ∑ χ ∈ Lowᶜ, ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
          ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖ := by
  let f := targetFourierTerm S T g h target
  have hDisjoint : Disjoint Low Lowᶜ := Finset.disjoint_left.mpr
    (fun χ hχ hNot => (Finset.mem_compl.mp hNot) hχ)
  have hSplit : (∑ χ ∈ Low, f χ) + (∑ χ ∈ Lowᶜ, f χ) = ∑ χ, f χ := by
    rw [← Finset.sum_union hDisjoint, Finset.union_compl]
  have hFull : (∑ χ, f χ) = (Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ) :=
    sum_target_fourier_eq_pair_count S T g h target
  have hRest := eq_sub_of_add_eq (hSplit.trans hFull)
  let c : ℂ := (Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ)
  have hc : ‖c‖ = (Fintype.card G : ℝ) * (targetPairCount S T g h target : ℝ) := by
    change ‖(Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ)‖ = _
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hNorm (χ : AddChar (Additive G) ℂ) :
      ‖f χ‖ = ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
        ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖ := by
    unfold f targetFourierTerm
    rw [norm_mul, norm_mul, χ.norm_apply, one_mul]
  calc
    ‖∑ χ ∈ Low, f χ‖ = ‖c - ∑ χ ∈ Lowᶜ, f χ‖ := congrArg norm hRest
    _ ≤ ‖c‖ + ‖∑ χ ∈ Lowᶜ, f χ‖ := norm_sub_le _ _
    _ ≤ ‖c‖ + ∑ χ ∈ Lowᶜ, ‖f χ‖ := add_le_add (le_refl _) (norm_sum_le _ _)
    _ = _ := by simp only [hc, hNorm]

/-- A partial Fourier sum with norm greater than the total amplitude of
the omitted characters guarantees a pair attaining the target. -/
theorem exists_pair_of_partial_fourier_dominance (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (Low : Finset (AddChar (Additive G) ℂ))
    (hBound : (∑ χ ∈ Lowᶜ, ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
        ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖) <
      ‖∑ χ ∈ Low, targetFourierTerm S T g h target χ‖) :
    ∃ s ∈ S, ∃ u ∈ T, g s * h u = target := by
  apply (target_pair_count_pos_iff S T g h target).mp
  by_contra! hb
  have hZero : targetPairCount S T g h target = 0 := Nat.eq_zero_of_le_zero hb
  have hLe := norm_partial_fourier_le_count_add_complement S T g h target Low
  rw [hZero, Nat.cast_zero, mul_zero, zero_add] at hLe
  exact (not_lt_of_ge hLe) hBound

/-- If the target is missing and a chosen partial sum exceeds a positive
threshold, one common character outside that partial sum has product
amplitude strictly above the threshold divided by the group order. -/
theorem exists_common_character_of_missing_target (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (Low : Finset (AddChar (Additive G) ℂ))
    (c : ℝ) (hc : 0 < c)
    (hPartial : c < ‖∑ χ ∈ Low, targetFourierTerm S T g h target χ‖)
    (hMissing : ¬ ∃ s ∈ S, ∃ u ∈ T, g s * h u = target) :
    ∃ χ : AddChar (Additive G) ℂ, χ ∉ Low ∧ c / (Fintype.card G : ℝ) <
      ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ * ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖ := by
  let m : ℝ := Fintype.card G
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hCard : (Lowᶜ.card : ℝ) ≤ m := by
    have hh := Finset.card_le_univ Lowᶜ
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change (Lowᶜ.card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  by_contra hNone
  push Not at hNone
  have hBound : (∑ χ ∈ Lowᶜ, ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
        ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖) ≤ c := calc
    _ ≤ ∑ _χ ∈ Lowᶜ, c / m :=
      Finset.sum_le_sum (fun χ hχ => hNone χ (Finset.mem_compl.mp hχ))
    _ = (Lowᶜ.card : ℝ) * (c / m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * (c / m) := mul_le_mul_of_nonneg_right hCard (div_pos hc hm).le
    _ = c := by field_simp
  exact hMissing (exists_pair_of_partial_fourier_dominance S T g h target Low (hBound.trans_lt hPartial))

/-- For two families of prime subsets, the Fourier dominance condition
selects a concrete pair. The shared-neighbour conditions at its union and
the two actual periods at the starter give a composite original SS pass. -/
theorem exists_starter_bpswSS_of_joint_target_dominance {a : ℕ}
    (ha : Nat.Prime a) (ha5 : 5 < a) (ha8 : a % 8 = 3) (haChar : jacobiSym 5 a = -1)
    (S T : Finset (Finset ℕ)) (label : ℕ → G) (target : G)
    (Low : Finset (AddChar (Additive G) ℂ))
    (hBound :
      let g (V : Finset ℕ) := ∏ p ∈ V, label p
      (∑ χ ∈ Lowᶜ, ‖∑ V ∈ S, χ (Additive.ofMul (g V))‖ *
          ‖∑ W ∈ T, χ (Additive.ofMul (g W))‖) <
        ‖∑ χ ∈ Low, targetFourierTerm S T g g target χ‖)
    (hLocal : ∀ V ∈ S, ∀ W ∈ T, (∏ p ∈ V, label p) * (∏ p ∈ W, label p) = target →
      let J := V ∪ W
      let P := ∏ p ∈ J, p
      J.Nonempty ∧ a ∉ J ∧ (∀ p ∈ J, p.Prime ∧ 5 < p ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1) ∧
        P ≡ 1 [MOD 40] ∧ (∀ p ∈ J, p - 1 ∣ a * P - 1 ∧ p + 1 ∣ a * P + 1) ∧
        orderOf (2 : ZMod a) ∣ P - 1 ∧ lucasRankMod 1 (-1) a (by simp) ∣ P - 1) :
    ∃ V ∈ S, ∃ W ∈ T, (∏ p ∈ V, label p) * (∏ p ∈ W, label p) = target ∧
      let N := a * ∏ p ∈ V ∪ W, p
      InputGuards N 0 ∧ bpswSS N = true ∧ ¬ N.Prime := by
  obtain ⟨V, hV, W, hW, hHit⟩ := exists_pair_of_partial_fourier_dominance S T
    (fun J => ∏ p ∈ J, label p) (fun J => ∏ p ∈ J, label p) target Low hBound
  obtain ⟨hJ, haJ, hPrime, hResidue, hNeighbours, hScalarOrder, hLucasRank⟩ := hLocal V hV W hW hHit
  obtain ⟨hGuard, hComposite, hSSWW, hReduced⟩ :=
    SharedNeighbourStarter.shared_neighbour_starter_iff_cofactor_index
      ha ha5 ha8 haChar haJ hJ hPrime hResidue hNeighbours
  have hTwo : Nat.Coprime 2 a := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hLu : lucasU (1 : ZMod a) (-1) ((∏ p ∈ V ∪ W, p) - 1) = 0 := by
    simpa only [Int.cast_one, Int.cast_neg] using
      (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) a hTwo (by simp) _).mpr hLucasRank
  exact ⟨V, hV, W, hW, hHit, hGuard,
    hSSWW.mpr (hReduced.mpr ⟨orderOf_dvd_iff_pow_eq_one.mp hScalarOrder, hLu⟩), hComposite⟩

end BPSW.JointTargetFourier

#check @BPSW.JointTargetFourier.sum_target_fourier_eq_pair_count
#check @BPSW.JointTargetFourier.norm_partial_fourier_le_count_add_complement
#check @BPSW.JointTargetFourier.exists_pair_of_partial_fourier_dominance
#check @BPSW.JointTargetFourier.exists_common_character_of_missing_target
#print axioms BPSW.JointTargetFourier.sum_target_fourier_eq_pair_count
#print axioms BPSW.JointTargetFourier.norm_partial_fourier_le_count_add_complement
#print axioms BPSW.JointTargetFourier.exists_pair_of_partial_fourier_dominance
#print axioms BPSW.JointTargetFourier.exists_common_character_of_missing_target
#check @BPSW.JointTargetFourier.exists_starter_bpswSS_of_joint_target_dominance
#print axioms BPSW.JointTargetFourier.exists_starter_bpswSS_of_joint_target_dominance
