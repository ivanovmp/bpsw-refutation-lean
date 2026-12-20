import BPSW.PoolSupply

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PoolSigns BPSW.PoolClass

namespace BPSW.PoolPrivate

structure Base where
  I : Finset ℕ
  M : Finset ℕ
  B : Finset ℕ
  U : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  p : ℕ → ℝ
  ρ : ℝ
  pos : 0 < ρ
  nonempty : I.Nonempty
  hb : B ⊆ M
  hu : ∀ i ∈ I, U i ⊆ M
  hv : ∀ i ∈ I, V i ⊆ M
  hd : ∀ i ∈ I, Disjoint (V i) (U i)
  hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1
  hm : ∀ i ∈ I, ρ ≤ mass p (U i) (V i)

variable (b : Base) {r i j : ℕ}

def key (i : ℕ) := b.M.sup id + 1 + i

theorem fresh (i : ℕ) : key b i ∉ b.M := by
  intro h
  have hh : key b i ≤ b.M.sup id := Finset.le_sup (f := id) h
  unfold key at hh
  omega

noncomputable def coin (r : ℕ) :=
  if r ∈ b.M then b.p r else
    let i := r - (b.M.sup id+1)
    b.ρ / mass b.p (b.U i) (b.V i)

theorem old (hr : r ∈ b.M) : coin b r = b.p r := if_pos hr

theorem own (i : ℕ) : coin b (key b i) = b.ρ / mass b.p (b.U i) (b.V i) := by
  rw [coin,if_neg (fresh b i)]
  simp [key]

theorem same {A C : Finset ℕ} (ha : A ⊆ b.M) (hc : C ⊆ b.M) :
    mass (coin b) A C = mass b.p A C := by
  unfold mass
  congr 1
  · exact Finset.prod_congr rfl fun r hr => old b (ha hr)
  · exact Finset.prod_congr rfl fun r hr => congrArg (fun x => 1-x) (old b (hc hr))

noncomputable def draw (b : Base) : Draw where
  I := b.I
  M := b.M ∪ b.I.image (key b)
  B := b.B
  U i := insert (key b i) (b.U i)
  V := b.V
  p := coin b
  ρ := b.ρ
  pos := b.pos
  nonempty := b.nonempty
  hb := b.hb.trans Finset.subset_union_left
  hu i hi := Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    ((b.hu i hi).trans Finset.subset_union_left)
  hv i hi := (b.hv i hi).trans Finset.subset_union_left
  hd i hi := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_mono (b.hv i hi) (fresh b i),b.hd i hi⟩
  hp := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · rw [old b h]
      exact b.hp r h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hpos := b.pos.trans_le (b.hm i hi)
    rw [own]
    exact ⟨div_nonneg b.pos.le hpos.le,(div_le_one hpos).mpr (b.hm i hi)⟩
  hm := by
    intro i hi
    have hh := b.pos.trans_le (b.hm i hi)
    change mass (coin b) (insert (key b i) (b.U i)) (b.V i) = b.ρ
    rw [mass,Finset.prod_insert (Finset.notMem_mono (b.hu i hi) (fresh b i)),mul_assoc]
    change coin b (key b i) * mass (coin b) (b.U i) (b.V i) = b.ρ
    rw [same b (b.hu i hi) (b.hv i hi),own,div_mul_cancel₀ _ hh.ne']

theorem diag (hi : i ∈ b.I) : shared (draw b) i i = b.ρ := by
  rw [shared,Finset.inter_self,Finset.inter_self]
  exact (draw b).hm i hi

theorem off (hi : i ∈ b.I) (hj : j ∈ b.I) (hij : i ≠ j) :
    shared (draw b) i j = mass b.p (b.U i ∩ b.U j) (b.V i ∩ b.V j) := by
  have he : (draw b).U i ∩ (draw b).U j = b.U i ∩ b.U j := by
    ext r
    change r ∈ insert (key b i) (b.U i) ∩ insert (key b j) (b.U j) ↔ _
    by_cases hr : r ∈ b.M
    · have h1 : r ≠ key b i := fun e => fresh b i (e ▸ hr)
      have h2 : r ≠ key b j := fun e => fresh b j (e ▸ hr)
      simp [h1,h2]
    have h1 := Finset.notMem_mono (b.hu i hi) hr
    have h2 := Finset.notMem_mono (b.hu j hj) hr
    have hk : key b i ≠ key b j := fun h => hij (Nat.add_left_cancel h)
    simp only [Finset.mem_inter,Finset.mem_insert,h1,h2,or_false,false_and]
    exact iff_false_intro fun h => hk (h.1.symm.trans h.2)
  rw [shared,he]
  exact same b (Finset.inter_subset_left.trans (b.hu i hi))
    (Finset.inter_subset_left.trans (b.hv i hi))

theorem middle (i : ℕ) :
    (((draw b).B ∩ (draw b).U i).card:ℝ) + (∑ r ∈ (draw b).B, (draw b).p r) =
    ((b.B ∩ b.U i).card:ℝ) + ∑ r ∈ b.B, b.p r := by
  have he : (draw b).B ∩ (draw b).U i = b.B ∩ b.U i := by
    ext r
    change r ∈ b.B ∩ insert (key b i) (b.U i) ↔ _
    by_cases hr : r ∈ b.B
    · have hk : r ≠ key b i := fun e => fresh b i (e ▸ b.hb hr)
      simp [hk]
    simp [hr]
  rw [he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r hr => old b (b.hb hr))

end BPSW.PoolPrivate

#check @BPSW.PoolPrivate.fresh
#check @BPSW.PoolPrivate.old
#check @BPSW.PoolPrivate.own
#check @BPSW.PoolPrivate.same
#check @BPSW.PoolPrivate.draw
#check @BPSW.PoolPrivate.diag
#check @BPSW.PoolPrivate.off
#check @BPSW.PoolPrivate.middle
#print axioms BPSW.PoolPrivate.fresh
#print axioms BPSW.PoolPrivate.old
#print axioms BPSW.PoolPrivate.own
#print axioms BPSW.PoolPrivate.same
#print axioms BPSW.PoolPrivate.draw
#print axioms BPSW.PoolPrivate.diag
#print axioms BPSW.PoolPrivate.off
#print axioms BPSW.PoolPrivate.middle
