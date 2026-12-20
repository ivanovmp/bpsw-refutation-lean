import BPSW.BandSize
import BPSW.BandColors
import BPSW.MarkChoose

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter 

namespace BPSW.BandFamily


open BPSW.BandGrid BPSW.BandSize BPSW.MarkHarmonic

structure Family (K b : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop where
  small : I ⊆ Finset.range (K+1)
  card : I.card = K
  band : ∀ i ∈ I, P i ⊆ MarkEuler.band (2^lo K b i) (2^hi K b i)
  price : ∀ i ∈ I, (MarkModel.E (P i))^2 ≤ 200 / (2:ℝ)^g K b
  size : ∀ i ∈ I, 1 ≤ mass (P i) ∧ mass (P i) ≤ (g K b:ℝ)+8
  sign : ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ P i) → (∏ i ∈ I, f i) ≡ 1 [MOD 6]

variable {K b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem exists_family (hK : Even K) (hg : 32 ≤ g K b) :
    ∃ I P, Family K b I P := by
  have hl (i : ℕ) : 2 ≤ lo K b i := by
    have hh := (lower (C := 2) (by omega : 10*2+4 ≤ g K b) i).1
    omega
  choose c hc h using (fun i => MarkChoose.choose (hl i) (step K b i) hg)
  let P (i : ℕ) := MarkColor.part (2^lo K b i) (2^hi K b i) (c i)
  obtain ⟨I,hs,hi,he⟩ := BandColors.choose hK (fun i _ => hc i)
  refine ⟨I,P,hs,hi,fun i _ => (h i).1,fun i _ => (h i).2.2.1,fun i _ => (h i).2.2.2,?_⟩
  intro f hf
  refine Nat.ModEq.trans (BandColors.congr ?_) he
  intro i hi'
  have hv := (h i).2.1 _ (hf i hi')
  exact hv.trans (Nat.mod_eq_of_lt (by rcases hc i with h'|h' <;> omega)).symm

theorem disjoint (h : Family K b I P) (hg : 1 ≤ g K b) :
    Set.PairwiseDisjoint (I : Set ℕ) P := by
  have he (i j : ℕ) (hi' : i ∈ I) (hj : j ∈ I) (hij : i < j) : Disjoint (P i) (P j) := by
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    have ht := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band i hi' hp)).1).2
    have hu := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band j hj hp')).1).1
    exact (not_le_of_gt hu) (ht.trans (Nat.pow_le_pow_right (by decide) (separated hg hij).le))
  intro i hi' j hj hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact he i j hi' hj h'
  · exact (he j i hj hi' h').symm

end BPSW.BandFamily

#check @BPSW.BandFamily.exists_family
#check @BPSW.BandFamily.disjoint
#print axioms BPSW.BandFamily.exists_family
#print axioms BPSW.BandFamily.disjoint
