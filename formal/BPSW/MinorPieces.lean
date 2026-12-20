import BPSW.MinorPad
import BPSW.MinorBand

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPieces


open BPSW.MinorArray BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.MinorMask
open BPSW.MinorAverage BPSW.TagChoice BPSW.PairTags BPSW.BandFamily BPSW.BandGrid
variable {J b N k v y L V m : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ}

noncomputable def piece (F : Tests I P (m+1)) (r : ℕ → Tags I P) (i : ℕ) : Mask :=
  fun a c p => ∑ z : Draw I P m,
    if Nat.log 2 (total z.2) = i then
      if accept (r a) (r c) z ∧ test F (r a) (r c) z p then μ z else 0
    else 0

theorem size (hf : Family J b I P) (X : Arr I P m) :
    0 < total X ∧ total X ≤ 2^(m * MinorBand.R J b I) := by
  have he (f : Tags I P) : product f ≤ 2^(MinorBand.R J b I) := by
    rw [← extend_prod,MinorBand.R,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun i hi' =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hf.band i hi' (extend_mem f i hi'))).1).2
  have hp (f : Tags I P) : 0 < product f :=
    TagChoice.positive (fun i hi' p hp' => (Finset.mem_filter.mp (hf.band i hi' hp')).2) f
  refine ⟨Finset.prod_pos fun i _ => hp (X i),?_⟩
  refine (Finset.prod_le_prod' (fun i _ => he (X i))).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,mul_comm]

theorem split (hf : Family J b I P) (hm : m*MinorBand.R J b I < b)
    (F : Tests I P (m+1)) (r : ℕ → Tags I P) (a c : ℕ) (p : MinorCount.Pair) :
    combine b (piece F r) a c p =
      kept μ (accept (r a) (r c)) (test F (r a) (r c)) p := by
  unfold combine piece kept
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hi : Nat.log 2 (total z.2) < b := Nat.log_lt_of_lt_pow
    (size hf z.2).1.ne' ((size hf z.2).2.trans_lt (Nat.pow_lt_pow_right (by decide) hm))
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr hi)]

theorem cheap (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hj : 3*J ≤ b) (hb : 2 ≤ b) (hm : m ≤ b) (ht : m*MinorBand.R J b I < b)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, b^222 ≤ p) {F : Tests I P (m+1)}
    (hF : Safe F b (2^v)) (hg : 244 ≤ g J b) {r : ℕ → Tags I P}
    (hr : ∀ a ∈ tags I P y, product (r a) = a) :
    Cheap b (2^y) L V (tags I P y) S T D B (combine b (piece F r)) := by
  intro ac hac z hz
  obtain ⟨hac',hcop⟩ := Finset.mem_filter.mp hac
  obtain ⟨h0,h1⟩ := Finset.mem_product.mp hac'
  have ha := PairTags.bounds hf hg y _ h0
  have hc := PairTags.bounds hf hg y _ h1
  have hh := cost h hf hj hb hm hp hF (r ac.1) (r ac.2)
    (by rw [hr _ h0]; exact ⟨ha.2.1,ha.2.2.1⟩)
    (by rw [hr _ h1]; exact ⟨hc.2.1,hc.2.2.1⟩)
    (by rwa [hr _ h0,hr _ h1]) (abs_le.mpr (Finset.mem_Icc.mp hz))
  rw [hr _ h0,hr _ h1] at hh
  simp only [split hf ht]
  exact hh

end BPSW.MinorPieces

#check @BPSW.MinorPieces.size
#check @BPSW.MinorPieces.split
#check @BPSW.MinorPieces.cheap
#print axioms BPSW.MinorPieces.size
#print axioms BPSW.MinorPieces.split
#print axioms BPSW.MinorPieces.cheap
