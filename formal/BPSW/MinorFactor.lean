import BPSW.MinorGraph

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFactor


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

noncomputable def fee (I : Finset ℕ) (P : ℕ → Finset ℕ) (i : ℕ) : ℝ :=
  (MinorProb.V I P)^2/↑(2^i:ℕ)

noncomputable def mass (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) : ℝ :=
  1/(MinorProb.V I P)^m

theorem rate_eq (hf : Family J b I P) (d : Draw I P m) (i : ℕ) :
    fee I P i * mass I P (m+1) * rate i d = μ d := by
  have hp := (MinorPieces.size hf d.2).1
  have hn := zero_lt_one.trans_le (MinorVertex.one_le hf)
  unfold fee mass rate μ MinorProb.prob
  rw [pow_succ]
  field_simp
  rw [pow_succ']

theorem combine (hf : Family J b I P) (e : Edge I P m) (i Y : ℕ)
    (u v : ℂ) (h : conj u*v = (wt D B e.2.1:ℂ)) :
    (fee I P i:ℂ)*((mass I P (m+1):ℂ)*conj u*scalar b Y i e*v) =
      phase b Y e*((wt D B e.2.1:ℂ)*(μ e.2.2:ℂ)) := by
  rw [← h,← rate_eq hf _ i,Complex.ofReal_mul,Complex.ofReal_mul,scalar]
  ring

theorem subset (h : Box b N k v y L V S T D B) (F : Tests I P (m+1))
    (r : ℕ → Tags I P) (A : Finset ℕ) (Y i : ℕ) :
    edges F r Y i A S T ⊆ edges F r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)) := by
  apply Finset.filter_subset_filter
  have hp := Finset.product_subset_product h.left h.right
  exact Finset.product_subset_product (Finset.Subset.refl _)
    (Finset.product_subset_product (Finset.product_subset_product hp hp) (Finset.Subset.refl _))

end BPSW.MinorFactor

#check @BPSW.MinorFactor.rate_eq
#check @BPSW.MinorFactor.combine
#check @BPSW.MinorFactor.subset
#print axioms BPSW.MinorFactor.rate_eq
#print axioms BPSW.MinorFactor.combine
#print axioms BPSW.MinorFactor.subset
