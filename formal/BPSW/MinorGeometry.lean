import BPSW.MinorGraph
import BPSW.MinorSupport

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorGeometry


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

theorem position (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) :
    pos (left r e) = (total e.2.2.2 * e.1.2 * e.2.1.1.1,e.2.1.2.2) := by
  have hc := (Finset.mem_product.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1).1).2
  simp only [pos,left,total_fill,hr _ hc]

theorem determinant (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) :
    MinorNear.det (pos (left r e)) (pos (right r e)) = (total e.2.2.2:ℤ)*z e := by
  rw [right,position hr he,position hr (reverse_mem e he)]
  simp only [MinorNear.det,rev,Prod.fst_swap,Prod.snd_swap,z,det,ArcGate.t,Nat.cast_mul]
  ring

theorem dyad (hf : Family J b I P) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) :
    2^i ≤ total e.2.2.2 ∧ total e.2.2.2 < 2*2^i := by
  have hl := (Finset.mem_filter.mp he).2.2.1
  rw [← hl,← pow_succ']
  exact ⟨Nat.pow_log_le_self _ (MinorPieces.size hf _).1.ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩

theorem geometry (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a) (hu : 0 < U)
    (F : Tests I P (m+1)) (Y i L V : ℕ) (S T : Finset ℕ) :
    MinorSupport.Geometry (vertices I P (m+1) U L V) (K F r b Y i A S T) pos U (2^i*Y) := by
  refine ⟨hu,fun x hx => (Finset.mem_filter.mp hx).2.2.2,
    fun x hx => (Finset.mem_filter.mp hx).2.2.1,?_⟩
  intro x _ y _ hxy
  unfold K at hxy
  obtain ⟨e,he,rfl,rfl⟩ := MinorPush.edge _ _ _ _ hxy
  rw [determinant hr he,Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc]
  have hz : |z e| ≤ (Y:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp he).2.1)
  rw [← Int.natCast_natAbs] at hz
  exact Nat.mul_le_mul (dyad hf he).2.le (by exact_mod_cast hz)

end BPSW.MinorGeometry

#check @BPSW.MinorGeometry.position
#check @BPSW.MinorGeometry.determinant
#check @BPSW.MinorGeometry.dyad
#check @BPSW.MinorGeometry.geometry
#print axioms BPSW.MinorGeometry.position
#print axioms BPSW.MinorGeometry.determinant
#print axioms BPSW.MinorGeometry.dyad
#print axioms BPSW.MinorGeometry.geometry
