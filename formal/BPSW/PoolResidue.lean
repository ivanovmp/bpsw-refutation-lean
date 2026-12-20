import BPSW.PoolExpand
import BPSW.PoolProgression

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolTrim

namespace BPSW.PoolResidue

variable {X i j : ℕ} {F H : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ}

structure Data (b : Base) (w : ℕ → Finset ℕ) (X : ℕ) : Prop where
  fair : Fair b
  cap : ∀ i ∈ b.I, i ≤ X
  prime : Primes b.M
  high : ∀ i ∈ b.I, Primes (w i)
  split : ∀ i ∈ b.I, Disjoint b.M (w i)
  localLow : ∀ i ∈ b.I, ∀ j ∈ b.I, ∀ r ∈ agree b i j, Nat.ModEq r j i
  localHigh : ∀ i ∈ b.I, ∀ j ∈ b.I, ∀ r ∈ w i ∩ w j, Nat.ModEq r j i

def others (b : Base) (w : ℕ → Finset ℕ) (i : ℕ) (F H : Finset ℕ) :=
  (matchesAt b i F).filter fun j => H ⊆ w j

theorem small (hi : i ∈ b.I) : labels b i ⊆ b.M :=
  Finset.union_subset (b.hu i hi) (b.hv i hi)

theorem pos (h : Primes F) : 0 < modulus F :=
  Finset.prod_pos fun _ hr => (h _ hr).pos

variable (s : Data b w X)
include s

theorem count (hi : i ∈ b.I) (hf : F ⊆ labels b i) (hh : H ⊆ w i) :
    (others b w i F H).card * (modulus F * modulus H) ≤ X := by
  have ha := hf.trans (small hi)
  have hp : Primes F := fun _ h => s.prime _ (ha h)
  have hq : Primes H := fun _ h => s.high i hi _ (hh h)
  refine PoolProgression.count (Nat.mul_pos (pos hp) (pos hq)) (s.cap i hi) ?_
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hj
  obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hl
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp ht
  refine ⟨hne,s.cap j hj',PoolProgression.crt hp hq ((s.split i hi).mono ha hh) ?_⟩
  intro r h
  rcases Finset.mem_union.mp h with h|h
  · exact s.localLow i hi j hj' r (hu h)
  exact s.localHigh i hi j hj' r (Finset.mem_inter.mpr ⟨hh h,hr h⟩)

theorem price (hi : i ∈ b.I) (hf : F ⊆ labels b i) (hh : H ⊆ w i) :
    (others b w i F H).card * (modulus H:ℝ) ≤ (X:ℝ) / modulus F := by
  have hp := pos (F := F) (fun _ h => s.prime _ (small hi (hf h)))
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (modulus H:ℝ)]
  exact_mod_cast count s hi hf hh

theorem plain (hi : i ∈ b.I) (hf : F ⊆ labels b i) :
    ((matchesAt b i F).card:ℝ) ≤ (X:ℝ) / modulus F := by
  simpa [others,modulus] using price s hi hf (Finset.empty_subset _)

theorem weighted (hi : i ∈ b.I) (hf : F ⊆ labels b i) :
    ∑ j ∈ matchesAt b i F, common w i j ≤
      (2:ℝ)^(w i).card * ((X:ℝ) / modulus F) := by
  let f (H : Finset ℕ) (j : ℕ) := if H ⊆ w j then (modulus H:ℝ) else 0
  calc
    _ ≤ ∑ j ∈ matchesAt b i F, ∑ H ∈ (w i).powerset, f H j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : common w i j = f (w i ∩ w j) j := by
        simp [common,f,Finset.inter_subset_right,modulus]
      rw [he]
      exact Finset.single_le_sum (f := fun H => f H j)
        (fun H _ => ite_nonneg (Nat.cast_nonneg _) le_rfl)
        (Finset.mem_powerset.mpr Finset.inter_subset_left)
    _ = ∑ H ∈ (w i).powerset, (others b w i F H).card * (modulus H:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [f,← Finset.sum_filter,others,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ _H ∈ (w i).powerset, (X:ℝ) / modulus F :=
      Finset.sum_le_sum fun _ h => price s hi hf (Finset.mem_powerset.mp h)
    _ = _ := by simp [Finset.sum_const]

end BPSW.PoolResidue

#check @BPSW.PoolResidue.small
#check @BPSW.PoolResidue.pos
#check @BPSW.PoolResidue.count
#check @BPSW.PoolResidue.price
#check @BPSW.PoolResidue.plain
#check @BPSW.PoolResidue.weighted
#print axioms BPSW.PoolResidue.small
#print axioms BPSW.PoolResidue.pos
#print axioms BPSW.PoolResidue.count
#print axioms BPSW.PoolResidue.price
#print axioms BPSW.PoolResidue.plain
#print axioms BPSW.PoolResidue.weighted
