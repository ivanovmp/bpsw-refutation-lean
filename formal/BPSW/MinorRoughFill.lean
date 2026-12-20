import BPSW.MinorFixIndex
import BPSW.MinorTagSplit
import BPSW.MinorSpacingPrice
import BPSW.MinorHigherMarginal

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRoughFill


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

open BPSW.MinorHigherMarginal
open BPSW.MinorArray (Arr Pick)
open BPSW.PairTags (tags)
open BPSW.MinorTrial (lowerSet)
open BPSW.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

theorem by_fibers {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β) (f : α → β)
    (R : ℝ) (h : ∀ a ∈ A, f a ∈ B)
    (hg : ∀ b ∈ B, ((A.filter fun a => f a = b).card:ℝ) ≤ R) :
    (A.card:ℝ) ≤ B.card * R := by
  have hmap : Set.MapsTo f A B := fun a ha => h a ha
  calc
    _ = ∑ _a ∈ A, (1:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := (Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _b ∈ B, R := by
      apply Finset.sum_le_sum
      intro b hb
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact hg b hb
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

noncomputable def fill (E : Finset (Edge d)) (i : ↥d.I) (X : Arr d.I d.P 1) :=
  E.filter fun e => matchAbove i (d.r e.1.1.1) X

theorem count (hp : 0 < p) (X : Arr d.I d.P 1) :
    ((fill (hits d t x i p w) i X).card:ℝ) ≤
    ((↑(width d.b+1:ℕ):ℝ)^8000*(lowerSet d.I d.P i).card)*(8*(↑(2^d.y:ℕ):ℝ)/p+1) := by
  let A := fill (hits d t x i p w) i X
  let T := (tags d.I d.P d.y).filter (fun a => (d.r a i).val = p ∧
    ∀ j : ↥d.I, i < j → d.r a j = X 0 j)
  let B := (Finset.univ : Finset (Pick d.I (width d.b+1))) ×ˢ T
  let f := fun e : Edge d => (e.1.2.1.1,e.1.1.1)
  refine le_trans (by_fibers A B f (8*(↑(2^d.y:ℕ):ℝ)/p+1) ?_ ?_) ?_
  · intro e he
    obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
    obtain ⟨hl,_,heq,_⟩ := MinorFixedCode.mem.mp he
    have hm := (MinorEdgeWeights.mem.mp hl).1
    have hg := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1).1
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,heq,hh⟩⟩
  · rintro ⟨q,a⟩ _
    apply MinorFixedCode.card (t:=t) (x:=x) (i:=i) (w:=w) hp _ _ q a
    · intro e he
      exact Prod.mk.inj (Finset.mem_filter.mp he).2
    · exact fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold B Pick
    rw [Finset.card_product,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d.hf.card,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (MinorTagSplit.card_le d.r i p (X 0) d.sec))
      (pow_nonneg (Nat.cast_nonneg _) _)

theorem bound (h : (hits d t x i p w).Nonempty) (X : Arr d.I d.P 1) :
    (5*(d.b:ℝ)^192/↑(2^d.y:ℕ))*(1/(↑(width d.b+1:ℕ):ℝ)^8000)*
      ((fill (hits d t x i p w) i X).card:ℝ) ≤ 210/(d.b:ℝ)^258 := by
  obtain ⟨e,he⟩ := h
  obtain ⟨hl,_,hp,_⟩ := MinorFixedCode.mem.mp he
  obtain ⟨hpr,hb,hy⟩ := new_prime hl hp
  have hm : p ∈ d.P i.val := hp ▸ (d.r e.1.1.1 i).property
  have hb' : 0 < d.b := lt_of_lt_of_le (by decide) d.hb
  have hc : (lowerSet d.I d.P i).card^20 ≤ p :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (pow_pos hb' 8000)) 20).trans (d.trial i p hm)
  refine le_trans (mul_le_mul_of_nonneg_left (count (t:=t) (x:=x) (w:=w) (i:=i) hpr.pos X)
    (mul_nonneg (by positivity) (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)))) ?_
  rw [← mul_assoc,← mul_assoc, mul_assoc (5*(d.b:ℝ)^192/↑(2^d.y:ℕ)) _ ((↑(width d.b+1:ℕ):ℝ)^8000),
    div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))),mul_one]
  exact MinorSpacingPrice.bound d.hb hb hy hc

end BPSW.MinorRoughFill

#check @BPSW.MinorRoughFill.by_fibers
#check @BPSW.MinorRoughFill.count
#check @BPSW.MinorRoughFill.bound
#print axioms BPSW.MinorRoughFill.by_fibers
#print axioms BPSW.MinorRoughFill.count
#print axioms BPSW.MinorRoughFill.bound
