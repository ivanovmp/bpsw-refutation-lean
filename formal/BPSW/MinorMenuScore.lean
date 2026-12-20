import BPSW.MinorFilter
import BPSW.MinorScore

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorMenuScore


open BPSW.MinorFilter BPSW.MinorScore
variable {ι κ τ : Type} [Fintype ι] [Fintype τ] {A : Menu ι κ τ} {M : ℕ}

def args (A : Menu ι κ τ) (M : ℕ) :=
  Finset.Icc 1 M ×ˢ insert A.den (Finset.univ.image A.scale)

theorem congr (hl : Legal A M) {f g : Probe}
    (he : ∀ u ∈ args A M, f u.1 u.2 ↔ g u.1 u.2) : OK A f ↔ OK A g := by
  have h1 (q) (hq : q ∈ A.picks) : f (A.first q) A.den ↔ g (A.first q) A.den :=
    he (A.first q,A.den) (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (hl.fst q hq),Finset.mem_insert_self _ _⟩)
  have h2 (i : ι) : omegaSum A i f = omegaSum A i g := by
    refine Finset.sum_congr rfl fun t _ => congrArg (A.wt t * ·)
      (Finset.sum_congr rfl fun p hp => ?_)
    have h : f (shift A i t p) (A.scale i) ↔ g (shift A i t p) (A.scale i) :=
      he (shift A i t p,A.scale i) (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (hl.snd i t p hp),Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem A.scale (Finset.mem_univ i))⟩)
    simp only [h]
  unfold OK
  simp_rw [h2]
  exact and_congr (forall_congr' fun q => forall_congr' fun hq => not_congr (h1 q hq)) Iff.rfl

omit [Fintype τ] in
theorem card (A : Menu ι κ τ) (M : ℕ) :
    (args A M).card ≤ M*(Fintype.card ι+1) := by
  rw [args,Finset.card_product,Nat.card_Icc,show M+1-1=M by omega]
  refine Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact Finset.card_image_le.trans (Finset.card_univ.le)

theorem cuts (hl : Legal A M) (f : ℕ → ℕ → ℝ → Prop)
    (h : ∀ j, 0 < j → ∀ Q, Cuts (f j Q) (16*j)) :
    Cuts (fun r => OK A (fun j Q => f j Q r)) (M*(Fintype.card ι+1)*(16*M)) := by
  refine MinorScore.weaken (MinorScore.combine (S:=args A M)
    (A:=fun u => f u.1 u.2) (k:=fun _ => 16*M) ?_
    (fun _ _ he => congr hl he)) ?_
  · intro u hu
    obtain ⟨hj,hm⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hu).1
    exact MinorScore.weaken (h _ hj _) (Nat.mul_le_mul_left _ hm)
  · rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card A M)

end BPSW.MinorMenuScore

#check @BPSW.MinorMenuScore.congr
#check @BPSW.MinorMenuScore.card
#check @BPSW.MinorMenuScore.cuts
#print axioms BPSW.MinorMenuScore.congr
#print axioms BPSW.MinorMenuScore.card
#print axioms BPSW.MinorMenuScore.cuts
