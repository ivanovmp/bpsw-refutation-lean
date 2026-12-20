import BPSW.HitDesign
import BPSW.CutExperiment

set_option Elab.async false
set_option maxHeartbeats 500000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitCoins BPSW.HitDeletion
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum
open BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.HitPaid

variable {ι β : Type*} [Fintype ι] {d : ℕ}

theorem extend {p target d : ℕ} {S T : Finset ℕ}
    (h : OldConditions p target d (modulus S)) (hs : S ⊆ T) :
    OldConditions p target d (modulus T) := by
  obtain ⟨m,r,he,hm,hr,hc,ht⟩ := h.succ_split
  exact ⟨h.pred_dvd,h.pred_mod,m,r,he,hm,hr.trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hs),hc,ht⟩

/-- All prefix labels have been paid before the draw. -/
structure Paid (G : Pool ι d) where
  F : Finset ι
  nonempty : F.Nonempty
  target : ℕ
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 2 ≡ 1 [MOD d]
  rep : ∀ i, (G.v (G.b i) : ZMod d) = G.b i
  sign : ∀ i, 13 < G.b i ∧ Residues (G.b i)
  paid : ∀ i ∈ F, OldConditions (G.b i) target d (modulus ∅)
  rest : ∀ i ∈ G.I, OldConditions (G.b i) target d (modulus (G.w i))

variable {G : Pool ι d} (D : Paid G)

/-- All points surviving a deletion still have their full successor parts. -/
theorem valid (a : Finset (ℕ ⊕ ι)) (X : Finset ℕ) (i : ι)
    (hi : i ∈ survivors (population G) G.I a X ∪ D.F) :
    OldConditions (G.b i) D.target d (modulus (high (setup G.highPrime G.I) a \ X)) := by
  rcases Finset.mem_union.mp hi with h | h
  · have hh := HitDeletion.original (population G) G.I a X i h
    apply extend (D.rest i hh)
    have he := high_eq G.highPrime G.I G.w i (G.sub i hh)
    exact he ▸ (show high (setup G.highPrime G.I) (labels G.w i) ⊆
      high (setup G.highPrime G.I) a \ X from kept (population G) G.I a X i h)
  · exact extend (D.paid i h) (Finset.empty_subset _)

variable {M : Finset β} {l : Labels M} {P : Population ι l d} {a : Finset β}

structure Retained (c : Cut P a) (F X : Finset ℕ) (target : ℕ) (cap ζ : ℝ) : Prop where
  avoid : Disjoint X c.T
  small : c.T.card ≤ P.k
  sub : F ⊆ c.C.image P.b
  old : ∀ i ∈ c.C.image P.b, OldConditions i target d (modulus c.T)
  bound : ((c.C.image P.b).card : ℝ) ≤ cap
  error : c.δ = ((c.C.image P.b).card : ℝ) * ζ

noncomputable def cap (e : ℝ) := G.I.card * G.ρ + e + D.F.card

def Room (e ζ : ℝ) (k : ℕ) : Prop :=
  G.R + (↑(G.s+1 : ℕ) : ℝ) * (1 + (↑(G.D+1 : ℕ) : ℝ) * G.degree) +
    (G.m : ℝ) * G.degree + 1600 * (G.qmax : ℝ)^2 * (cap D e * ζ) ≤
      G.I.card * G.ρ - 2*e - k * (G.degree : ℝ)

theorem retain {a : Finset (ℕ ⊕ ι)} {X : Finset ℕ} {other : Finset ℕ → Prop}
    {e ζ : ℝ} {k : ℕ} (h : HitBase.event (population G) G.I e other a)
    (hx : (X ∩ high (setup G.highPrime G.I) a).card ≤ k)
    (hz : 0 ≤ ζ) (hs : Room D e ζ k) :
    ∃ c : Cut (population G) a, Retained c (D.F.image G.b) X D.target (cap D e) ζ := by
  obtain ⟨c,ht,hb,hc,hδ⟩ := HitCut.exists_cut (population G) G.I D.F a X
    (marg G) h.2 hx hz hs
  have hn : (c.C.image (population G).b).card = c.C.card :=
    Finset.card_image_of_injective _ G.inj
  refine ⟨c,?_,(Finset.card_le_card c.subT).trans h.1.2,?_,?_,?_,?_⟩
  · rw [ht]
    exact Finset.disjoint_left.mpr fun _ hy hu => (Finset.mem_sdiff.mp hu).2 hy
  · rw [hc]
    exact Finset.image_mono G.b Finset.subset_union_right
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [ht]
    rw [hc,hb] at hi
    exact valid D a X i hi
  · rw [hn,hc,hb]
    have hu := (HitCut.size (population G) G.I a X h.2 hx).2
    refine le_trans ?_ (add_le_add hu (le_refl (D.F.card : ℝ)))
    exact_mod_cast Finset.card_union_le (survivors (population G) G.I a X) D.F
  · rw [hn,hδ]

end BPSW.HitPaid

#check @BPSW.HitPaid.extend
#check @BPSW.HitPaid.valid
#check @BPSW.HitPaid.retain
#print axioms BPSW.HitPaid.extend
#print axioms BPSW.HitPaid.valid
#print axioms BPSW.HitPaid.retain
