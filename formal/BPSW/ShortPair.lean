import BPSW.ShortJoin

set_option Elab.async false
set_option maxHeartbeats 450000
open scoped BigOperators Classical
open BPSW.ShortJoin

namespace BPSW.ShortPair

structure Pack (S : Finset ℕ) (M z : ℕ) where
  U : Family
  B : Family
  iu : inside U S
  ib : inside B S
  dis : Disjoint U B
  lu : level U M
  lb : level B (M*z)

variable {S T : Finset ℕ} {M N z : ℕ} (a : Pack S M z) (b : Pack T N z)

def lower := a.U ∪ a.B

theorem lower_level (hz : 1 ≤ z) : level (lower a) (M*z) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · exact (a.lu u h).trans (Nat.le_mul_of_pos_right _ hz)
  · exact a.lb u h

def merge (h : Disjoint S T) : Pack (S ∪ T) (M*N) z where
  U := join a.U b.U
  B := join a.B b.U ∪ join a.U b.B
  iu := maps a.iu b.iu
  ib := by
    intro u hu
    exact (Finset.mem_union.mp hu).elim (maps a.ib b.iu u) (maps a.iu b.ib u)
  dis := Finset.disjoint_union_right.mpr
    ⟨ShortJoin.disjoint h a.iu b.iu a.ib b.iu (.inl a.dis),
     ShortJoin.disjoint h a.iu b.iu a.iu b.ib (.inr b.dis)⟩
  lu := bound h a.iu b.iu a.lu b.lu
  lb := by
    intro u hu
    rcases Finset.mem_union.mp hu with h' | h'
    · simpa only [mul_right_comm M z N] using bound h a.ib b.iu a.lb b.lu u h'
    · simpa only [mul_assoc] using bound h a.iu b.ib a.lu b.lb u h'

noncomputable def model (S : Finset ℕ) (g : ℕ → ℝ) := ∏ i ∈ S, (1-g i)

structure Sandwich (a : Pack S M z) (g : ℕ → ℝ) : Prop where
  pos : 0 ≤ model S g
  hi : model S g ≤ eval a.U g
  lo : eval a.U g - model S g ≤ -eval a.B g

def Error (a : Pack S M z) (g : ℕ → ℝ) (e : ℝ) :=
  -eval a.B g ≤ e * eval a.U g

variable {g : ℕ → ℝ} {e f : ℝ}

theorem values (h : Disjoint S T) (g : ℕ → ℝ) :
    eval (merge a b h).U g = eval a.U g * eval b.U g ∧
    eval (merge a b h).B g = eval a.B g * eval b.U g + eval a.U g * eval b.B g := by
  refine ⟨product h a.iu b.iu g,?_⟩
  change eval (join a.B b.U ∪ join a.U b.B) g = _
  rw [ShortJoin.add (ShortJoin.disjoint h a.ib b.iu a.iu b.ib (.inl a.dis.symm)),
    product h a.ib b.iu, product h a.iu b.ib]

theorem combine (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g) :
    Sandwich (merge a b h) g := by
  have he : model (S ∪ T) g = model S g * model T g := Finset.prod_union h
  obtain ⟨hu,hv⟩ := values a b h g
  have hA := ha.pos.trans ha.hi
  have hB := hb.pos.trans hb.hi
  refine ⟨he.symm ▸ mul_nonneg ha.pos hb.pos,?_,?_⟩
  · rw [he,hu]
    exact mul_le_mul ha.hi hb.hi hb.pos hA
  · rw [he,hu,hv]
    have h1 := mul_le_mul_of_nonneg_right ha.lo hB
    have h2 := mul_le_mul_of_nonneg_left hb.lo hA
    have h3 := mul_nonneg (sub_nonneg.mpr ha.hi) (sub_nonneg.mpr hb.hi)
    linarith only [h1,h2,h3]

theorem errors (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g)
    (hu : Error a g e) (hv : Error b g f) : Error (merge a b h) g (e+f) := by
  obtain ⟨hU,hB⟩ := values a b h g
  unfold Error at *
  rw [hU,hB]
  linarith only [mul_le_mul_of_nonneg_right hu (hb.pos.trans hb.hi),
    mul_le_mul_of_nonneg_left hv (ha.pos.trans ha.hi)]

theorem controls (ha : Sandwich a g) (hu : Error a g e) (he : e < 1) :
    (1-e) * model S g ≤ eval (lower a) g ∧ eval (lower a) g ≤ model S g ∧
    model S g ≤ eval a.U g ∧ eval a.U g ≤ model S g / (1-e) := by
  rw [lower,ShortJoin.add a.dis]
  unfold Error at hu
  refine ⟨?_,by linarith only [ha.lo],ha.hi,(le_div_iff₀ (sub_pos.mpr he)).mpr ?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left ha.hi (sub_nonneg.mpr he.le)]
  · linarith only [hu,ha.lo]

end BPSW.ShortPair

#check @BPSW.ShortPair.lower_level
#check @BPSW.ShortPair.values
#check @BPSW.ShortPair.combine
#check @BPSW.ShortPair.errors
#check @BPSW.ShortPair.controls
#print axioms BPSW.ShortPair.lower_level
#print axioms BPSW.ShortPair.values
#print axioms BPSW.ShortPair.combine
#print axioms BPSW.ShortPair.errors
#print axioms BPSW.ShortPair.controls
