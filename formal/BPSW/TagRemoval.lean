import BPSW.TagChoice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagRemoval


open BPSW.TagChoice BPSW.MarkPoint

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {z : ℕ}

theorem marks_eq (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) (i : ↥I) (hz : product f ∣ z) :
    marks (P i) (z / (f i).val) = marks (P i) (z / product f) := by
  let T := (Finset.univ : Finset ↥I).erase i
  let r := ∏ j ∈ T, (f j).val
  have he : product f = (f i).val * r :=
    (Finset.mul_prod_erase Finset.univ (fun j => (f j).val) (Finset.mem_univ i)).symm
  have ht := hp _ i.property _ (f i).property
  have hdiv : z / (f i).val = r * (z / product f) := by
    have hh := Nat.mul_div_cancel' hz
    conv_lhs => lhs; rw [← hh]
    rw [he,mul_assoc,Nat.mul_div_cancel_left _ ht.pos]
  rw [hdiv]
  ext q
  simp only [marks,Finset.mem_filter]
  refine ⟨fun ⟨hq,h⟩ => ⟨hq,?_⟩,fun ⟨hq,h⟩ => ⟨hq,dvd_mul_of_dvd_right h r⟩⟩
  have hq' := hp _ i.property q hq
  refine (hq'.dvd_mul.mp h).resolve_left ?_
  intro h'
  obtain ⟨j,hj,hqj⟩ := (hq'.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp h'
  have hn := (Finset.mem_erase.mp hj).1
  have hj' := hp _ j.property _ (f j).property
  have he' := ((Nat.dvd_prime hj').mp hqj).resolve_left hq'.ne_one
  exact Finset.disjoint_left.mp (hd j.property i.property (fun e => hn (Subtype.ext e)))
    (f j).property (he' ▸ hq)

noncomputable def L (I : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) : ℝ :=
  ∏ i : ↥I, (1 + (ω (P i) x : ℝ))

theorem one_le (I : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) : 1 ≤ L I P x :=
  Finset.one_le_prod (fun _ _ => le_add_of_nonneg_right (Nat.cast_nonneg _))

noncomputable def piece (S : Finset ℕ) (z q : ℕ) : ℝ :=
  if q ∣ z then 1 / (1 + (ω S (z/q) : ℝ)) else 0

theorem term_eq (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) (z : ℕ) :
    (∏ i : ↥I, piece (P i) z (f i).val) =
      if product f ∣ z then 1 / L I P (z / product f) else 0 := by
  by_cases hz : product f ∣ z
  · rw [if_pos hz,L,one_div,← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [piece,if_pos ((TagChoice.dvd_iff hp hd f).mp hz i),one_div,ω,ω,marks_eq hp hd f i hz]
  rw [if_neg hz]
  obtain ⟨i,hi⟩ := not_forall.mp (mt (TagChoice.dvd_iff hp hd f).mpr hz)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end BPSW.TagRemoval

#check @BPSW.TagRemoval.marks_eq
#check @BPSW.TagRemoval.one_le
#check @BPSW.TagRemoval.term_eq
#print axioms BPSW.TagRemoval.marks_eq
#print axioms BPSW.TagRemoval.one_le
#print axioms BPSW.TagRemoval.term_eq
