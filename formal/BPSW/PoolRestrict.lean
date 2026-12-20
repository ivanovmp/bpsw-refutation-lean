import BPSW.PaidDesign

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.PaidFamily BPSW.PaidDesign

namespace BPSW.PoolRestrict

variable {X r p : ℕ} (f : Family X) {U : Finset ℕ} (hu : U ⊆ f.W)
    (hn : U.Nonempty) (B : Finset ℕ)

def keep : Family X where
  W := U
  S := U.biUnion (labels f) \ B
  nonempty := hn
  prime p hp := f.prime p (hu hp)
  signs p hp := f.signs p (hu hp)
  interval p hp := f.interval p (hu hp)
  compatible p hp q hq := f.compatible p (hu hp) q (hu hq)
  carries := by
    intro r hr
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
    obtain ⟨hd,hS⟩ := Finset.mem_inter.mp he
    exact ⟨(f.carries r hS).1,(f.carries r hS).2.1,p,hp,Nat.dvd_of_mem_primeFactors hd⟩
  simple := by
    intro r hr q hq
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
    exact f.simple r (Finset.mem_inter.mp he).2 q (hu hq)

theorem sub : (keep f hu hn B).S ⊆ f.S := by
  intro r hr
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
  exact (Finset.mem_inter.mp he).2

theorem eq (hp : p ∈ U) :
    labels (keep f hu hn B) p = labels f p \ B := by
  ext r
  constructor
  · intro h
    obtain ⟨hr,hs⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hr,sub f hu hn B hs⟩,
      (Finset.mem_sdiff.mp hs).2⟩
  · intro h
    obtain ⟨hr,hs⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hr⟩,hs⟩⟩

theorem support_sub (i : ↥U) : support (keep f hu hn B) i ⊆ labels f i.val := by
  rw [support,eq f hu hn B i.property]
  exact Finset.sdiff_subset

def paid (f : Family X) := pred f ∪ succ f

theorem paid_sub : paid (keep f hu hn B) ⊆ paid f ∪ B := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨hl,hr,p,hp,hd⟩ := (mem_pred _).mp h
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_pred f).mpr ⟨hl,hr,p,hu hp,hd⟩))
  · obtain ⟨hl,hr,he,p,hp,hd⟩ := (mem_succ _).mp h
    by_cases hB : r ∈ B
    · exact Finset.mem_union_right _ hB
    have hh : r ∉ f.S := by
      intro hS
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,hS⟩⟩,hB⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_succ f).mpr ⟨hl,hr,hh,p,hu hp,hd⟩))

theorem fixed {F : Finset ℕ} (hF : F ⊆ U) (hp : ∀ i ∈ F, labels f i = B) :
    ∃ F' : Finset ↥(keep f hu hn B).W, F'.card = F.card ∧
      ∀ i ∈ F', support (keep f hu hn B) i = ∅ := by
  let e : ↥F ↪ ↥U := ⟨fun i => ⟨i.val,hF i.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥U => x.val) h)⟩
  refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe],?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  change labels (keep f hu hn B) j.val = ∅
  rw [eq f hu hn B (hF j.property),hp _ j.property,Finset.sdiff_self]

end BPSW.PoolRestrict

#check @BPSW.PoolRestrict.sub
#check @BPSW.PoolRestrict.eq
#check @BPSW.PoolRestrict.support_sub
#check @BPSW.PoolRestrict.paid_sub
#check @BPSW.PoolRestrict.fixed
#print axioms BPSW.PoolRestrict.sub
#print axioms BPSW.PoolRestrict.eq
#print axioms BPSW.PoolRestrict.support_sub
#print axioms BPSW.PoolRestrict.paid_sub
#print axioms BPSW.PoolRestrict.fixed
