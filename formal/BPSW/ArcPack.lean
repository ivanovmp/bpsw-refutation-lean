import BPSW.ArcBox

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcPack


open BPSW.ArcBox BPSW.PairFiber
variable {S T : Finset ℕ} {X : ℕ}

def n (p : ℕ × ℕ) : ℤ := ↑(p.1 * (1+p.2) : ℕ)
noncomputable def f (S T : Finset ℕ) (D B : ℕ → ℝ) (p : ℕ × ℕ) :=
  F S T D B 1 p.2
noncomputable def raw (D B : ℕ → ℝ) (x : Triple) := D x.2.1 * B x.2.2

theorem fold (A : Finset ℕ) (D B : ℕ → ℝ) (g : ℤ → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    (∑ x ∈ box A S T, g (num x) * raw D B x) =
      ∑ p ∈ A ×ˢ Finset.Icc 1 X, g (n p) * f S T D B p := by
  simp only [box,Finset.sum_product,raw,n,f,F,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hl,hh⟩ := h u hu v hv
  have ht : u*v-1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Finset.sum_eq_single_of_mem _ ht]
  · simp only [num,base,one_mul,show 1+(u*v-1)=u*v by omega,ite_true]
  intro l _ hn
  simp only [one_mul,if_neg (by omega : u*v ≠ 1+l),mul_zero]

theorem double (A : Finset ℕ) (D B : ℕ → ℝ) (w : ℤ → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    (∑ x ∈ box A S T, ∑ y ∈ box A S T, w ((num x:ℤ) - num y) * (raw D B x * raw D B y)) =
    ∑ p ∈ A ×ˢ Finset.Icc 1 X, ∑ q ∈ A ×ˢ Finset.Icc 1 X,
      w (n p - n q) * (f S T D B p * f S T D B q) := by
  let g (t : ℤ) := ∑ y ∈ box A S T, w (t - num y) * raw D B y
  refine Eq.trans ?_ ((fold A D B g h).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    unfold g
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold g
  rw [fold A D B (fun t => w (n p - t)) h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

end BPSW.ArcPack

#check @BPSW.ArcPack.fold
#check @BPSW.ArcPack.double
#print axioms BPSW.ArcPack.fold
#print axioms BPSW.ArcPack.double
