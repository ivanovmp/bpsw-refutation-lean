import BPSW.MinorPieces

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFlat


open BPSW.MinorArray BPSW.MinorPad BPSW.MinorCount BPSW.MinorKernel BPSW.MinorMask
open BPSW.MinorFill BPSW.TagChoice BPSW.PairOverlap
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

abbrev Edge (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := (ℕ × ℕ) × Pair × Draw I P m

def grid (S T : Finset ℕ) := (S ×ˢ T) ×ˢ (S ×ˢ T)
def z (e : Edge I P m) := det e.1.1 e.1.2 e.2.1

def Live (F : Tests I P (m+1)) (r : ℕ → Tags I P) (Y i : ℕ) (e : Edge I P m) :=
  z e ∈ window Y ∧ Nat.log 2 (total e.2.2.2) = i ∧
  accept (r e.1.1) (r e.1.2) e.2.2 ∧ test F (r e.1.1) (r e.1.2) e.2.2 e.2.1

noncomputable def edges (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (Y i : ℕ) (A S T : Finset ℕ) : Finset (Edge I P m) :=
  (good A ×ˢ (grid S T ×ˢ Finset.univ)).filter (Live F r Y i)

noncomputable def phase (b Y : ℕ) (e : Edge I P m) :=
  κ b Y (z e-e.1.2+e.1.1)

theorem raw (b Y a c : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) (f : Mask) :
    (∑ l ∈ window Y, κ b Y (l-c+a)*coeff S T D B f a c l) =
    ∑ p ∈ grid S T, if det a c p ∈ window Y then
      κ b Y (det a c p-c+a)*((wt D B p:ℂ)*(f a c p:ℂ)) else 0 := by
  simp only [coeff,layer,Finset.sum_filter,Finset.mul_sum,grid]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hw : wt D B p = 0
  · simp [hw]
  split
  next hz =>
    rw [Finset.sum_eq_single_of_mem (det a c p) hz]
    · simp [hw]
    intro l _ hl
    simp [hl.symm]
  next hz =>
    exact Finset.sum_eq_zero fun l hl => by
      have hh : det a c p ≠ l := fun he => hz (he.symm ▸ hl)
      simp [hh]

theorem flat (b Y i : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ)
    (F : Tests I P (m+1)) (r : ℕ → Tags I P) :
    MinorLayer.sum b Y A (coeff S T D B (MinorPieces.piece F r i)) =
      ∑ e ∈ edges F r Y i A S T, phase b Y e*((wt D B e.2.1:ℂ)*(μ e.2.2:ℂ)) := by
  rw [MinorLayer.sum,edges,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun ac _ => ?_
  rw [raw,Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hz : det ac.1 ac.2 p ∈ window Y
  · rw [if_pos hz]
    simp only [MinorPieces.piece,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hi : Nat.log 2 (total d.2) = i
    · by_cases ht : accept (r ac.1) (r ac.2) d ∧ test F (r ac.1) (r ac.2) d p
      · simp [Live,phase,z,hz,hi,ht.1,ht.2]
      simp only [Live,phase,z,hz,hi,true_and,if_true,if_neg ht,Complex.ofReal_zero,mul_zero]
    simp [Live,z,hi]
  simp [Live,z,hz]

end BPSW.MinorFlat

#check @BPSW.MinorFlat.raw
#check @BPSW.MinorFlat.flat
#print axioms BPSW.MinorFlat.raw
#print axioms BPSW.MinorFlat.flat
