import BPSW.MinorLabel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice BPSW.MinorArray BPSW.MinorPad BPSW.MinorLabel

namespace BPSW.MinorArrowCount

variable {J b y m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

private theorem tag_card (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) :
    Fintype.card (Tags I P) ≤ 2^MinorBand.R J b I := by
  have hprime : ∀ i ∈ I, MasterCrt.Primes (P i) := by
    intro i hi p hp
    exact (Finset.mem_filter.mp (hf.band i hi hp)).2
  have hinj := TagChoice.injective hprime (BandFamily.disjoint hf hg)
  have hpos (f : Tags I P) : 0 < product f ∧ product f ≤ 2^MinorBand.R J b I := by
    have h := MinorPieces.size hf (m := 1) (fun _ => f)
    simpa only [total, Fin.prod_univ_one, one_mul] using h
  calc
    _ = (Finset.univ : Finset (Tags I P)).card := Finset.card_univ.symm
    _ ≤ (Finset.Icc 1 (2^MinorBand.R J b I)).card :=
      Finset.card_le_card_of_injOn product
        (fun f _ => Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hpos f).1, (hpos f).2⟩) hinj.injOn
    _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]

private theorem draw_card (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (m : ℕ) :
    Fintype.card (Draw I P m) ≤ (m+1)^I.card * 2^(m*MinorBand.R J b I) := by
  simp only [Draw, Pick, Arr, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [mul_comm m (MinorBand.R J b I), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tag_card hf hg) _)

private theorem good_card (hf : Family J b I P) (hg : 244 ≤ BandGrid.g J b) (y : ℕ) :
    (PairOverlap.good (PairTags.tags I P y)).card ≤ ((2:ℕ)^y)^2 := by
  have ht : PairTags.tags I P y ⊆ Finset.Ico (2^y) (2*2^y) := by
    intro a ha
    have h := PairTags.bounds hf hg y a ha
    exact Finset.mem_Ico.mpr ⟨h.2.1, h.2.2.1⟩
  have hcard : (PairTags.tags I P y).card ≤ 2^y := by
    refine (Finset.card_le_card ht).trans_eq ?_
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ (PairTags.tags I P y ×ˢ PairTags.tags I P y).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ _ := by
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul hcard hcard

theorem card (hf : Family J b I P) (hg : 244 ≤ BandGrid.g J b)
    (hy : (PairTags.tags I P y).Nonempty) (r : ℕ → Tags I P) (i m : ℕ) (C : Finset MinorLine.Vec) :
    (MinorLabel.arrows (m:=m) r (PairTags.tags I P y) (2^y) i C).card ≤
      (m+1)^I.card * 2^(3*((m+1)*MinorBand.R J b I)+2) * C.card^2 := by
  let A := PairTags.tags I P y
  let Y := (2:ℕ)^y
  let R := MinorBand.R J b I
  have hwin : (MinorKernel.window Y).card ≤ 4*Y := by
    have hY : 1 ≤ Y := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2:ℕ)))
    rw [MinorKernel.window, Int.card_Icc]
    omega
  have hExp : m*R+3*y+2 ≤ 3*((m+1)*R)+2 := calc
    _ ≤ m*R+3*R+2 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (MinorMenu.band_size hf hy)) _) _
    _ = (m+3)*R+2 := by ring
    _ ≤ (3*(m+1))*R+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = _ := by ring
  calc
    _ ≤ ((PairOverlap.good A ×ˢ ((Finset.univ : Finset (Draw I P m)) ×ˢ MinorKernel.window Y))
        ×ˢ (C ×ˢ C)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = ((PairOverlap.good A).card * (Fintype.card (Draw I P m) * (MinorKernel.window Y).card))
        * C.card^2 := by simp only [Finset.card_product, Finset.card_univ, pow_two]
    _ ≤ (Y^2 * (((m+1)^I.card * 2^(m*R)) * (4*Y))) * C.card^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (good_card hf hg y) (Nat.mul_le_mul
        (draw_card hf (by omega) m) hwin))
    _ = (m+1)^I.card * 2^(m*R+3*y+2) * C.card^2 := by
      unfold Y
      rw [pow_add, pow_add, show (2:ℕ)^(3*y) = (2^y)^3 by rw [mul_comm 3 y, pow_mul]]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExp))

theorem norm (hf : Family J b I P) {r : ℕ → Tags I P} {i : ℕ} {C : Finset MinorLine.Vec}
    {e : Arrow I P m} (he : e ∈ MinorLabel.arrows (m:=m) r (PairTags.tags I P y) (2^y) i C) :
    ‖MinorLabel.factor b (2^y) i e‖ ≤ 1/(↑(m+1:ℕ):ℝ)^I.card := by
  let d := e.1.2.1
  let M := (↑(m+1:ℕ):ℝ)^I.card
  have hlog : Nat.log 2 (total d.2) = i := (Finset.mem_filter.mp he).2.1
  have htot := (MinorPieces.size hf d.2).1
  have hlow : (2:ℕ)^i ≤ total d.2 := by
    rw [← hlog]
    exact Nat.pow_log_le_self _ htot.ne'
  have hlow' : (↑(2^i:ℕ):ℝ) ≤ (total d.2 : ℝ) := by exact_mod_cast hlow
  have hM : 0 < M := by unfold M; positivity
  have hD : (0:ℝ) < (total d.2 : ℝ) := by exact_mod_cast htot
  have hV := MinorVertex.one_le hf
  have hden : 0 < (total d.2:ℝ)*M*MinorProb.V I P :=
    mul_pos (mul_pos hD hM) (zero_lt_one.trans_le hV)
  have hn : 0 ≤ MinorGraph.rate i d := div_nonneg (by positivity) hden.le
  have hr : MinorGraph.rate i d ≤ 1/M := by
    apply (div_le_div_iff₀ hden hM).mpr
    calc
      _ ≤ (total d.2:ℝ)*M := mul_le_mul_of_nonneg_right hlow' hM.le
      _ ≤ (total d.2:ℝ)*M*MinorProb.V I P :=
        le_mul_of_one_le_right (mul_nonneg hD.le hM.le) hV
      _ = _ := (one_mul _).symm
  rw [MinorLabel.factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  exact (mul_le_of_le_one_right hn (MinorKernel.norm_le _ _ _)).trans hr

end BPSW.MinorArrowCount

#check @BPSW.MinorArrowCount.card
#check @BPSW.MinorArrowCount.norm
#print axioms BPSW.MinorArrowCount.card
#print axioms BPSW.MinorArrowCount.norm
