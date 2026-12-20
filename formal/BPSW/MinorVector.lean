import BPSW.MinorVertex
import BPSW.MinorUnique
import BPSW.MinorPieces

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped Classical
open BPSW.BandFamily BPSW.MinorVertex BPSW.MinorCell BPSW.MinorArray

namespace BPSW.MinorVector

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

noncomputable def vec (S T : Finset ℕ) (D B : ℕ → ℝ) (x : Vertex I P m) : ℂ :=
  if x.2.1 ∈ S ∧ x.2.2 ∈ T then ((D x.2.1*B x.2.2:ℝ):ℂ) else 0

variable {J b N k v y L V : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ}

theorem size (h : Box b N k v y L V S T D B) (x : Vertex I P m) :
    ‖vec S T D B x‖ ≤ (b:ℝ)^4 := by
  unfold vec
  split
  · rename_i hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h.size _ hx.1 _ hx.2
  · simp only [norm_zero]
    positivity

private theorem eq_of_pos_nz (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 1 ≤ BandGrid.g J b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v)
    {x x' : Vertex I P m} (hx : MinorArray.Unique x.1) (hx' : MinorArray.Unique x'.1)
    (he : pos x = pos x') (hnz : vec S T D B x ≠ 0) : vec S T D B x = vec S T D B x' := by
  have hmem : x.2.1 ∈ S ∧ x.2.2 ∈ T := by
    by_contra hn
    exact hnz (if_neg hn)
  have hD : D x.2.1 ≠ 0 := by
    intro hd
    apply hnz
    simp [vec, hmem, hd]
  have hr := h.roughL _ hmem.1 hD
  have hnot (p : ℕ) (hp : p.Prime) (hpW : p ≤ 2^v) : ¬ p ∣ x.2.1 :=
    hp.coprime_iff_not_dvd.mp (MinorDet.small hr hp.pos hpW).symm
  have hfirst : total x.1 * x.2.1 = total x'.1 * x'.2.1 := congrArg Prod.fst he
  have hdvd : total x'.1 ∣ total x.1 * x.2.1 := by
    rw [hfirst]
    exact dvd_mul_right _ _
  have ht := (MinorUnique.eq_of_dvd hf hg hW x.1 x'.1 hx hx' hdvd hnot).1
  have hu : x.2.1 = x'.2.1 :=
    Nat.eq_of_mul_eq_mul_left (MinorPieces.size hf x.1).1 (by simpa only [ht] using hfirst)
  have hs : (pos x).2 = (pos x').2 := congrArg Prod.snd he
  change x.2.2 = x'.2.2 at hs
  simp only [vec, hu, hs]

theorem const (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 1 ≤ BandGrid.g J b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v) (m U : ℕ) :
    ∃ F : (ℕ × ℕ) → ℂ, ∀ x ∈ vertices I P m U L V, vec S T D B x = F (pos x) := by
  let E := vertices I P m U L V
  let F (z : ℕ × ℕ) : ℂ :=
    if hz : ∃ y ∈ E, pos y = z ∧ vec S T D B y ≠ 0 then
      vec S T D B (Classical.choose hz)
    else 0
  refine ⟨F, ?_⟩
  intro x hx
  by_cases hs : ∃ y ∈ E, pos y = pos x ∧ vec S T D B y ≠ 0
  · have hchosen := Classical.choose_spec hs
    have hu : MinorArray.Unique x.1 := (Finset.mem_filter.mp hx).2.1
    have hv : MinorArray.Unique (Classical.choose hs).1 :=
      (Finset.mem_filter.mp hchosen.1).2.1
    simp only [F, dif_pos hs]
    exact (eq_of_pos_nz h hf hg hW hv hu hchosen.2.1 hchosen.2.2).symm
  · simp only [F, dif_neg hs]
    by_contra hn
    exact hs ⟨x, hx, rfl, hn⟩

end BPSW.MinorVector

#check @BPSW.MinorVector.vec
#check @BPSW.MinorVector.size
#check @BPSW.MinorVector.const
#print axioms BPSW.MinorVector.size
#print axioms BPSW.MinorVector.const
