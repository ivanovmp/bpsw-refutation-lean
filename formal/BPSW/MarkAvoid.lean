import BPSW.MarkSplit
import BPSW.MassRough
import BPSW.PrimeMask

set_option Elab.async false

namespace BPSW.MarkAvoid

def miss (P : Finset ℕ) (u v : ℕ) : Prop :=
  ∀ p ∈ P, ¬ u * v ≡ 1 [MOD p]

private theorem bad_eq {P : Finset ℕ} {u v : ℕ} (hm : miss P u v) :
    MarkSplit.bad P v u = u.primeFactors := by
  have hh : MarkSplit.hits P v u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    exact hm p hp he
  rw [MarkSplit.bad, hh, Finset.union_empty]

theorem rough {P : Finset ℕ} {u v z : ℕ} (hm : miss P u v)
    (hu : Disjoint (MassRough.small z) u.primeFactors) :
    Disjoint (PrimeMask.mask 1 z) (MarkSplit.bad P v u) := by
  rw [bad_eq hm]
  apply hu.mono_left
  intro p hp
  obtain ⟨hp, hz, _⟩ := PrimeMask.mem.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hz⟩, hp⟩

theorem prime {P : Finset ℕ} {u v z : ℕ} (hm : miss P u v) (hu : u.Prime) (hz : z < u) :
    Disjoint (PrimeMask.mask 1 z) (MarkSplit.bad P v u) := by
  apply rough hm
  rw [hu.primeFactors]
  apply Finset.disjoint_left.mpr
  intro p hp he
  obtain rfl := Finset.mem_singleton.mp he
  exact (not_le_of_gt hz) (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2

end BPSW.MarkAvoid

#check @BPSW.MarkAvoid.prime
#check @BPSW.MarkAvoid.rough
#print axioms BPSW.MarkAvoid.prime
#print axioms BPSW.MarkAvoid.rough
