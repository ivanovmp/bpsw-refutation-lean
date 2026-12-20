import BPSW.PairCost
import BPSW.PairDet
import BPSW.TagBound

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairEnergy


open BPSW.BandFamily BPSW.BandGrid BPSW.PairTags BPSW.PairOverlap BPSW.PairFiber

noncomputable def main (A S T : Finset ℕ) (D B : ℕ → ℝ) :=
  ∑ x ∈ good A, PairDet.value S T D B x.1 x.2

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ} {K b k H V N : ℕ}

theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (h : Family K b I P) (hg : 244 ≤ g K b) (hk : 2 ≤ k)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (hy : ∀ y, (tags I P y).Nonempty → y ≤ k)
    (he : ∀ y ∈ Finset.range b, (tags I P y).Nonempty →
      main (tags I P y) S T D B ≤ (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2) :
    TagBound.Energy N b I P S T D B := by
  intro y hby
  by_cases hA : (tags I P y).Nonempty
  swap
  · have hh (l : ℕ) : TagRect.vector I P S T D B y l = 0 := by
      rw [PairTags.vector h (by omega) D B (fun u h1 v h2 => (hu u h1 v h2).1.le),
        Finset.not_nonempty_iff_eq_empty.mp hA,Finset.sum_empty]
    simp only [hh,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    positivity
  have hoff : off (tags I P y) (2*N/2^y) (F S T D B) = main (tags I P y) S T D B := by
    refine Finset.sum_congr rfl fun x h' => ?_
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h'
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hp
    obtain ⟨ha',hl,_,_⟩ := PairTags.bounds h hg y x.1 ha
    refine PairDet.sum ha' (PairTags.bounds h hg y x.2 hb').1 hc ?_
    intro u h1 v h2
    obtain ⟨h3,h4⟩ := hu u h1 v h2
    refine ⟨h3,lt_of_le_of_lt ((Nat.sub_le _ _).trans h4) ?_⟩
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hl)
    rw [mul_comm (2^y)]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hc := (abs_le.mp (PairCost.bound hb hN h hg hk (hy y hA) hs ht hv hx hd)).2
  rw [hoff] at hc
  linarith only [hc,he y hby hA]

end BPSW.PairEnergy

#check @BPSW.PairEnergy.bound
#print axioms BPSW.PairEnergy.bound
