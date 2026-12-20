import BPSW.MinorKernel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorLayer


open BPSW.MinorCount BPSW.MinorKernel BPSW.MinorCell BPSW.ArcSums BPSW.PairOverlap
variable {b Y : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

abbrev Coeff := ℕ → ℕ → ℤ → ℂ

noncomputable def raw (S T : Finset ℕ) (D B : ℕ → ℝ) : Coeff := fun a c z =>
  ∑ p ∈ layer a c S T D B z, (wt D B p:ℂ)

noncomputable def sum (b Y : ℕ) (A : Finset ℕ) (f : Coeff) :=
  ∑ ac ∈ good A, ∑ z ∈ window Y, κ b Y (z-ac.2+ac.1) * f ac.1 ac.2 z

theorem pair_eq (b Y a c : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) :
    ArcSplit.value (Finset.univ \ U b Y) Y S T D B a c =
    ∑ z ∈ window Y, κ b Y (z-c+a) * raw S T D B a c z := by
  let E := (S ×ˢ T) ×ˢ (S ×ˢ T)
  let f (p : Pair) := ArcSplit.entry (Finset.univ \ U b Y) Y a c
    (p.1.1*p.1.2) (p.2.1*p.2.2) * (wt D B p:ℂ)
  have he : ArcSplit.value (Finset.univ \ U b Y) Y S T D B a c = ∑ p ∈ E, f p := by
    simp only [ArcSplit.value,f,E,Finset.sum_product,wt]
  rw [he]
  simp only [raw,layer,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hw : wt D B p = 0
  · simp [f,hw]
  by_cases hz : |det a c p| ≤ (Y:ℤ)
  · rw [Finset.sum_eq_single_of_mem (det a c p) (show det a c p ∈ window Y from Finset.mem_Icc.mpr (abs_le.mp hz))]
    · unfold det at hz
      simp [f,ArcSplit.entry,hz,ArcGate.phase,det,κ,hw]
    intro z _ hne
    simp [hne.symm]
  have hn : det a c p ∉ window Y := fun he => hz (abs_le.mpr (Finset.mem_Icc.mp he))
  have hz' : ¬ |ArcGate.t a c (p.1.1*p.1.2) (p.2.1*p.2.2)| ≤ (Y:ℤ) := hz
  rw [show f p = 0 by simp [f,ArcSplit.entry,hz']]
  symm
  exact Finset.sum_eq_zero fun z hz => by
    have hh : det a c p ≠ z := fun e => hn (e.symm ▸ hz)
    simp [hh]

theorem total_eq (b Y : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) :
    total (Finset.univ \ U b Y) Y (good A) S T D B = sum b Y A (raw S T D B) :=
  Finset.sum_congr rfl fun _ _ => pair_eq _ _ _ _ _ _ _ _

theorem loss {f g : Coeff} {E : ℝ} (hb : 1 ≤ b) (hy : 0 < Y)
    (hG : 2*Y < ArcTask.modulus b) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y) (he : 0 ≤ E)
    (h : ∀ ac ∈ good A, ∀ z ∈ window Y, ‖f ac.1 ac.2 z - g ac.1 ac.2 z‖ ≤ E) :
    ‖sum b Y A f - sum b Y A g‖ ≤ (Y:ℝ)^2 * (16*(b:ℝ)^192 * E) := by
  have hc : A.card ≤ Y := by
    have hsub : A ⊆ Finset.Ico Y (2*Y) := fun a hh => Finset.mem_Ico.mpr (ha a hh)
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hc' : (good A).card ≤ Y^2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul hc hc
  unfold sum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ac ∈ good A, 16*(b:ℝ)^192 * E := by
      refine Finset.sum_le_sum fun ac hac => ?_
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hac).1
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (sum_bound hb hy hG (ha _ hl) (ha _ hr)) he))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (h ac hac z hz) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

end BPSW.MinorLayer

#check @BPSW.MinorLayer.pair_eq
#check @BPSW.MinorLayer.total_eq
#check @BPSW.MinorLayer.loss
#print axioms BPSW.MinorLayer.pair_eq
#print axioms BPSW.MinorLayer.total_eq
#print axioms BPSW.MinorLayer.loss
