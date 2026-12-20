import BPSW.MinorFactor
import BPSW.MinorVector

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorEnds


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorVector

theorem inside (D B : ℕ → ℝ) {e : Edge I P m} (he : e ∈ edges F r Y i A S T) :
    conj (vec S T D B (left r e)) * vec S T D B (right r e) = (wt D B e.2.1:ℂ) := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2).1
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp hl
  obtain ⟨hx,hs⟩ := Finset.mem_product.mp hr
  simp only [vec,right,left,rev,Prod.fst_swap,Prod.snd_swap,hu,hn,hx,hs,and_self,ite_true,
    map_mul,Complex.conj_ofReal,wt,Complex.ofReal_mul]
  ring

theorem outside (D B : ℕ → ℝ) {e : Edge I P m} {S' T' : Finset ℕ}
    (he : e ∈ edges F r Y i A S' T') (hn : e ∉ edges F r Y i A S T) :
    vec S T D B (left r e) = 0 ∨ vec S T D B (right r e) = 0 := by
  by_cases h : e.2.1.1.1 ∈ S ∧ e.2.1.2.2 ∈ T
  · right
    have hh : ¬ (e.2.1.2.1 ∈ S ∧ e.2.1.1.2 ∈ T) := by
      intro hx
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
      apply hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp ha).1,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1,hx.2⟩,
          Finset.mem_product.mpr ⟨hx.1,h.2⟩⟩,Finset.mem_univ _⟩⟩,hb⟩
    exact if_neg hh
  exact Or.inl (if_neg h)

end BPSW.MinorEnds

#check @BPSW.MinorEnds.inside
#check @BPSW.MinorEnds.outside
#print axioms BPSW.MinorEnds.inside
#print axioms BPSW.MinorEnds.outside
