import BPSW.MinorRoughFill
import BPSW.MinorMarkedProbe

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorExactCount

open MinorCase (Data)
open MinorMidpoint (Point Site Choice)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorFixedCode (hits)
open MinorLabel (source)
open MinorArray (Arr)
open MinorHigherMarginal (matchAbove)
open MinorMarkedProbe (probe)
open MinorMenu (high trial)
open MinorRoughFill (fill)

noncomputable def exactHits (d : Data) (t : Point) (x : Site d) (i : ↥d.I) (p : ℕ)
    (w : Choice d) : Finset (Edge d) :=
  (hits d t x i p w).filter fun e => e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1

variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

theorem mem {X : Arr d.I d.P 1} {e : Edge d}
    (he : e ∈ fill (exactHits d t x i p w) i X) :
    e ∈ links d t ∧ source d.r e = x ∧ (d.r e.1.1.1 i).val = p ∧
      matchAbove i (d.r e.1.1.1) X ∧ e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1 := by
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp he
  obtain ⟨hh, ht⟩ := Finset.mem_filter.mp he
  obtain ⟨hl, hx, hp, _⟩ := MinorFixedCode.mem.mp hh
  exact ⟨hl, hx, hp, hf, ht⟩

theorem probe_inj (X : Arr d.I d.P 1) :
    Set.InjOn (fun e => probe d e i) (fill (exactHits d t x i p w) i X) := by
  intro e he e' he' h
  obtain ⟨hl, hx, hp, hf, ht⟩ := mem he
  obtain ⟨hl', hx', hp', hf', ht'⟩ := mem he'
  exact MinorMarkedProbe.sharp_injective hl hl' (hx.trans hx'.symm) h (hp.trans hp'.symm)
    (fun j hj => (hf j hj).trans (hf' j hj).symm) ht ht'

theorem count (X : Arr d.I d.P 1) (f : MinorFilter.Probe)
    (h : ∀ e ∈ fill (exactHits d t x i p w) i X,
      ∀ e' ∈ fill (exactHits d t x i p w) i X,
      probe d e i < probe d e' i →
      f ((probe d e' i - probe d e i) * high i (X 0)) (2^BandGrid.lo 8000 d.b i.val)) :
    ((fill (exactHits d t x i p w) i X).card:ℝ) ≤
      1 + ∑ a ∈ (MinorMenu.data 8000 d.b d.y x.1).pairs i,
        if f (MinorFilter.shift (MinorMenu.data 8000 d.b d.y x.1) i X a)
          ((MinorMenu.data 8000 d.b d.y x.1).scale i) then (1:ℝ) else 0 := by
  let E := fill (exactHits d t x i p w) i X
  let A := MinorMenu.data 8000 d.b d.y x.1
  let G := (A.pairs i).filter fun a => f (MinorFilter.shift A i X a) (A.scale i)
  change (E.card:ℝ) ≤ 1 + ∑ a ∈ A.pairs i,
    if f (MinorFilter.shift A i X a) (A.scale i) then (1:ℝ) else 0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (E.card:ℝ) ≤ 1 + (G.card:ℝ)
  have hinj : Set.InjOn (fun e => probe d e i) E := probe_inj X
  have hnat : E.card ≤ 1 + G.card := by
    by_cases hE : E.Nonempty
    · let B := E.image fun e => probe d e i
      have hB : B.Nonempty := hE.image _
      obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image B id hB
      obtain ⟨e₀, he₀, h₀⟩ := Finset.mem_image.mp hr
      have hcard : (E.erase e₀).card ≤ G.card := by
        refine Finset.card_le_card_of_injOn (fun e => (probe d e₀ i, probe d e i)) ?_ ?_
        · intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          have hle : probe d e₀ i ≤ probe d e i := by
            rw [h₀]
            exact hmin _ (Finset.mem_image_of_mem _ he)
          have hlt := lt_of_le_of_ne hle (fun hq => hne (hinj he₀ he hq).symm)
          have htrial₀ : probe d e₀ i ∈ trial x.1 i := by
            rw [← (mem he₀).2.1]
            exact MinorMarkedProbe.mem_trial e₀ i
          have htrial : probe d e i ∈ trial x.1 i := by
            rw [← (mem he).2.1]
            exact MinorMarkedProbe.mem_trial e i
          refine Finset.mem_filter.mpr ⟨?_, h e₀ he₀ e he hlt⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htrial₀, htrial⟩, hlt⟩
        · intro e he e' he' hpair
          exact hinj (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he').2
            (congrArg Prod.snd hpair)
      rw [← Finset.card_erase_add_one he₀]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
      omega
  exact_mod_cast hnat

end BPSW.MinorExactCount

#check @BPSW.MinorExactCount.exactHits
#print axioms BPSW.MinorExactCount.exactHits
#check @BPSW.MinorExactCount.mem
#print axioms BPSW.MinorExactCount.mem
#check @BPSW.MinorExactCount.probe_inj
#print axioms BPSW.MinorExactCount.probe_inj
#check @BPSW.MinorExactCount.count
#print axioms BPSW.MinorExactCount.count
