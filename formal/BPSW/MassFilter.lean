import BPSW.MassRamp
import Mathlib.Data.List.Permutation

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MassRamp BPSW.MassRough

namespace BPSW.MassFilter


def orders (i : ℕ) := i.primeFactorsList.permutations.toFinset

noncomputable def piece (p R i : ℕ) (l : List ℕ) :=
  (l.map (ramp p R i)).prod / (l.length.factorial:ℝ)

noncomputable def weight (p R i : ℕ) :=
  ∑ l ∈ orders i, piece p R i l

variable {p R i n t z : ℕ}

private theorem perm {l : List ℕ} (h : l ∈ orders i) :
    l.Perm i.primeFactorsList := List.mem_permutations.mp (List.mem_toFinset.mp h)

private theorem eq_piece {l : List ℕ} (h : l ∈ orders i) :
    piece p R i l = piece p R i i.primeFactorsList := by
  rw [piece,piece,(perm h).length_eq,((perm h).map _).prod_eq]

theorem range (p R i : ℕ) : 0 ≤ weight p R i ∧ weight p R i ≤ 1 := by
  have hb (l : List ℕ) : 0 ≤ (l.map (ramp p R i)).prod ∧ (l.map (ramp p R i)).prod ≤ 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons]
      obtain ⟨hl,hu⟩ := MassRamp.range p R i a
      exact ⟨mul_nonneg hl ih.1,(mul_le_of_le_one_left ih.1 hu).trans ih.2⟩
  have hc : (orders i).card ≤ i.primeFactorsList.length.factorial :=
    (List.toFinset_card_le _).trans_eq (List.length_permutations _)
  have he : weight p R i = (orders i).card * piece p R i i.primeFactorsList := by
    rw [weight,Finset.sum_congr rfl (fun l h => eq_piece (p := p) (R := R) h),
      Finset.sum_const,nsmul_eq_mul]
  have hf : 0 < (i.primeFactorsList.length.factorial:ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [he,piece,← mul_div_assoc]
  exact ⟨div_nonneg (mul_nonneg (by positivity) (hb _).1) hf.le,
    (div_le_one hf).mpr ((mul_le_of_le_one_right (Nat.cast_nonneg _) (hb _).2).trans
      (Nat.cast_le.mpr hc))⟩

theorem full (hi : i ∈ rough n z) (hs : Squarefree i)
    (hu : ∀ q : ℕ, z ≤ q → ramp p R i q = 1) : weight p R i = 1 := by
  have hh : (i.primeFactorsList.map (ramp p R i)).prod = 1 := by
    refine List.prod_eq_one fun v hv => ?_
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have hp := Nat.prime_of_mem_primeFactorsList hq
    apply hu
    by_contra! h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,h.le⟩,hp⟩)
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have hc : (orders i).card = i.primeFactorsList.length.factorial := by
    rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _
      hs.nodup_primeFactorsList),List.length_permutations]
  rw [weight,Finset.sum_congr rfl (fun l h => eq_piece (p := p) (R := R) h),
    Finset.sum_const,nsmul_eq_mul,hc,piece,hh,mul_one_div,div_self]
  exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'

theorem vanish (hi : i ∈ Finset.Ioc n (2*n)) (ht : i ∉ rough n t)
    (hl : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R i q = 0) : weight p R i = 0 := by
  have hd : ¬Disjoint (small t) i.primeFactors := fun h =>
    ht (Finset.mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨q,hq,h⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hl',hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hh : (i.primeFactorsList.map (ramp p R i)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨q,Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h,
      hl q hl' hu⟩)
  exact Finset.sum_eq_zero fun l h => by rw [eq_piece h,piece,hh,zero_div]

end BPSW.MassFilter

#check @BPSW.MassFilter.range
#check @BPSW.MassFilter.full
#check @BPSW.MassFilter.vanish
#print axioms BPSW.MassFilter.range
#print axioms BPSW.MassFilter.full
#print axioms BPSW.MassFilter.vanish
