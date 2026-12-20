import BPSW.CutoffPad
import BPSW.CutoffTensor
import BPSW.CutoffKernel

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.SieveCrt BPSW.CutoffFiber BPSW.CutoffKernel

namespace BPSW.CutoffMass

variable {J Z j D A : ℕ} {s : Menu J} {H V : Finset ℕ} {ε : ℝ}

def fails (s : Menu J) (A : ℕ) (F : Finset ℕ) : Prop :=
  ∀ i, 2^(s.n i) < (∏ r ∈ F, Nat.gcd (r-1) (s.E i))^A

theorem bound (hz : 1 < Z) (hl : s.L^2 ≤ Z) (j : ℕ)
    (h : ∀ r ∈ H, r.Prime ∧ Z < r ∧ r ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hv : ∀ v ∈ V, ∃ F ⊆ H, F.card ≤ D ∧ (∏ r ∈ F, r) = v ∧ fails s A F) :
    (∑ v ∈ V, 1/(v:ℝ)) ≤ ε * (1 + j * (3528 / Real.log Z))^D := by
  have hp (r) (hr : r ∈ H) : r.Prime ∧ s.L < r := by
    have := s.hl
    exact ⟨(h r hr).1,lt_of_le_of_lt (by nlinarith) (h r hr).2.1⟩
  have make (v : ↥V) : ∃ t : Fin D → Option (↥H),
      (∏ i, (t i).elim 1 (fun r => r.val)) = v.val ∧
      ∀ k, 2^(s.n k) < (∏ i, (t i).elim 1 (fun r => Nat.gcd (r.val-1) (s.E k)))^A := by
    obtain ⟨F,hF,hd,hv',hb⟩ := hv _ v.property
    obtain ⟨t,ht⟩ := CutoffPad.pad hF hd
    refine ⟨t,(ht id).trans hv',fun k => ?_⟩
    rw [ht (fun r => Nat.gcd (r-1) (s.E k))]
    exact hb k
  choose t ht hb using make
  have hinj : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    rw [← ht x,he,ht]
  have hbad (x : ↥V) (y : Grid D s.L) (hk : ∀ i, K s (t x i) (y i) ≠ 0) :
      y ∈ exceptional s A D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (hb x k).trans_le ?_⟩
    exact Nat.pow_le_pow_left (Finset.prod_le_prod' fun i _ =>
      CutoffKernel.compare s hp (t x i) (y i) (hk i) k) _
  have hrow (x : ↥V) : (∏ i, ∑ u, K s (t x i) u) = 1/(x.val:ℝ) := by
    simp_rw [row s hp]
    rw [Finset.prod_div_distrib,Finset.prod_const_one,← Nat.cast_prod,ht]
  have htr := CutoffTensor.transfer (K s) (CutoffKernel.pos s) t hinj
    (exceptional s A D) hbad (column s hz hl j h)
  simp_rw [hrow] at htr
  rw [Finset.sum_coe_sort V (fun v => 1/(v:ℝ))] at htr
  have ht' := Nat.totient_pos.mpr (NeZero.pos s.L)
  have hy : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz)
  refine htr.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
  unfold Grid U
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card_units_eq_totient,Nat.cast_pow,div_pow]
  field_simp

end BPSW.CutoffMass

#check @BPSW.CutoffMass.bound
#print axioms BPSW.CutoffMass.bound
