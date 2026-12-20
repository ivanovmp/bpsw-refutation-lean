import BPSW.MasterCrt

set_option Elab.async false
set_option maxHeartbeats 420000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.ShortJoin

abbrev Family := Finset (Finset ℕ)

def inside (A : Family) (S : Finset ℕ) := ∀ U ∈ A, U ⊆ S
def level (A : Family) (M : ℕ) := ∀ U ∈ A, modulus U ≤ M
def pair (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
def join (A B : Family) := (A ×ˢ B).image pair
noncomputable def eval (A : Family) (g : ℕ → ℝ) := ∑ U ∈ A, ∏ i ∈ U, -g i

variable {S T : Finset ℕ} {A B C D : Family} {M N : ℕ}

theorem maps (ha : inside A S) (hb : inside B T) : inside (join A B) (S ∪ T) := by
  intro u hu
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact Finset.union_subset_union (ha x hx) (hb y hy)

private theorem recover (h : Disjoint S T) {x y : Finset ℕ} (hx : x ⊆ S) (hy : y ⊆ T) :
    (x ∪ y) ∩ S = x := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_union]
  exact ⟨fun ⟨hh,hi⟩ => hh.resolve_right (fun hj => Finset.disjoint_left.mp h hi (hy hj)),
    fun hi => ⟨Or.inl hi,hx hi⟩⟩

private theorem unique (h : Disjoint S T) {x y u v : Finset ℕ}
    (hx : x ⊆ S) (hy : y ⊆ T) (hu : u ⊆ S) (hv : v ⊆ T) (he : x ∪ y = u ∪ v) :
    x = u ∧ y = v := by
  constructor
  · rw [← recover h hx hy,he,recover h hu hv]
  · rw [← recover h.symm hy hx,Finset.union_comm y x,he,Finset.union_comm u v,
      recover h.symm hv hu]

theorem disjoint (h : Disjoint S T)
    (ha : inside A S) (hb : inside B T) (hc : inside C S) (hd : inside D T)
    (he : Disjoint A C ∨ Disjoint B D) : Disjoint (join A B) (join C D) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨u,v⟩,huv,hh⟩ := Finset.mem_image.mp hj
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  obtain ⟨rfl,rfl⟩ := unique h (hc u hu) (hd v hv) (ha x hx) (hb y hy) hh
  exact he.elim (fun e => Finset.disjoint_left.mp e hx hu)
    (fun e => Finset.disjoint_left.mp e hy hv)

theorem bound (h : Disjoint S T) (ha : inside A S) (hb : inside B T)
    (hu : level A M) (hv : level B N) : level (join A B) (M*N) := by
  intro i hi
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hh
  have hd := h.mono (ha x hx) (hb y hy)
  change modulus (x ∪ y) ≤ _
  rw [modulus,Finset.prod_union hd]
  exact Nat.mul_le_mul (hu x hx) (hv y hy)

theorem product (h : Disjoint S T) (ha : inside A S) (hb : inside B T) (g : ℕ → ℝ) :
    eval (join A B) g = eval A g * eval B g := by
  have hi : Set.InjOn pair ↑(A ×ˢ B) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv hh
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    obtain ⟨rfl,rfl⟩ := unique h (ha x hx) (hb y hy) (ha u hu) (hb v hv) hh
    rfl
  unfold eval join
  rw [Finset.sum_image hi, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => Finset.prod_union (h.mono (ha x hx) (hb y hy))

theorem add (h : Disjoint A B) (g : ℕ → ℝ) :
    eval (A ∪ B) g = eval A g + eval B g := Finset.sum_union h

end BPSW.ShortJoin

#check @BPSW.ShortJoin.maps
#check @BPSW.ShortJoin.disjoint
#check @BPSW.ShortJoin.bound
#check @BPSW.ShortJoin.product
#check @BPSW.ShortJoin.add
#print axioms BPSW.ShortJoin.maps
#print axioms BPSW.ShortJoin.disjoint
#print axioms BPSW.ShortJoin.bound
#print axioms BPSW.ShortJoin.product
#print axioms BPSW.ShortJoin.add
