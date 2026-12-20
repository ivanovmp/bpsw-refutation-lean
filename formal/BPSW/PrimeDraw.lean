import BPSW.PrimeInput

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PrimeInput

namespace BPSW.PrimeDraw

variable {X T Z R L i j r : ℕ} {s : Supply X T Z R}

structure Marginal (s : Supply X T Z R) where
  ρ : ℝ
  pos : 0 < ρ
  lower : ∀ i ∈ s.I, ρ * (2:ℝ)^(small T Z i).card * modulus (medium T Z i) ≤
    (T:ℝ)^(medium T Z i).card

theorem point (ht : 3 ≤ T) (r : ℕ) : 0 < prob T r ∧ prob T r ≤ 1 := by
  unfold prob
  split
  · norm_num
  next h =>
    have h1 : 0 < T := by omega
    have h2 : T < r := by omega
    exact ⟨div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr (h1.trans h2)),div_le_one_of_le₀ (by exact_mod_cast h2.le) (Nat.cast_nonneg _)⟩

noncomputable def base (v : Marginal s) : Base where
  I := s.I
  M := low Z
  B := mid T Z
  U := plus Z
  V := minus Z
  p := prob T
  ρ := v.ρ
  pos := v.pos
  nonempty := s.nonempty
  hb := Finset.filter_subset _ _
  hu _ _ := Finset.inter_subset_right
  hv _ _ := Finset.inter_subset_right
  hd _ hi := apart ((by decide : 1 < 13).trans (s.signs _ hi).1) _
  hp r _ := ⟨(point s.ht r).1.le,(point s.ht r).2⟩
  hm := by
    intro i hi
    have hp : 0 < modulus (medium T Z i) := Finset.prod_pos fun q h =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).1).pos
    rw [mass s hi,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),
      le_div_iff₀ (by positivity)]
    exact v.lower i hi

variable (v : Marginal s)

theorem fair : PoolExpand.Fair (base v) where
  pos r _ := (point s.ht r).1
  half := by
    intro i hi r hr
    change 1 - prob T r = prob T r
    rw [prob,if_pos (pred s hi hr)]
    norm_num

theorem cover (hl : 0 < L) (hu : L ≤ T) : PoolShort.Cover (base v) L :=
  PoolShort.cover (fair v) (fun _ h => (mem_low.mp h).1) hl hu fun _ _ => rfl

noncomputable def source (v : Marginal s) : PoolSupply.Source X (draw (base v)) where
  A := low T
  S := high Z R
  prime := s.prime
  signs := s.signs
  interval := s.interval
  high _ h := s.ht.trans (s.hz) |>.trans_lt (mem_high.mp h).2.1
  simple _ h i hi := s.simple i hi _ (mem_high.mp h).1 (mem_high.mp h).2.1
  low := by
    intro i hi r hr he hd
    have hh := s.smooth _ hi _ hr hd
    have h2 := hr.two_le
    have hu := (s.signs _ hi).1
    refine ⟨mem_low.mpr ⟨hr,by omega,hh⟩,Finset.mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,
      mem_low.mpr ⟨hr,by omega,hh.trans s.hz⟩⟩,?_⟩
    exact fun h => (not_lt.mpr (hh.trans s.hz)) (mem_high.mp h).2.1
  other := by
    intro i hi r hr he hd hn
    have h2 := hr.two_le
    have hh : r ≤ Z := le_of_not_gt fun h =>
      hn (mem_high.mpr ⟨hr,h,s.cap _ hi r hr hd h⟩)
    have hl := (mem_low (Z := Z)).mpr ⟨hr,by omega,hh⟩
    have hp : r ∈ plus Z i :=
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,hl⟩
    refine ⟨?_,Finset.mem_insert_of_mem hp⟩
    rcases le_or_gt r T with hu|hu
    · exact Finset.mem_union_left _ (mem_low.mpr ⟨hr,by omega,hu⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl,hu⟩)

private theorem successor (h : r ∣ i+1) (g : r ∣ j+1) : Nat.ModEq r j i :=
  Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr g).trans
    (Nat.modEq_zero_iff_dvd.mpr h).symm)

theorem data : PoolResidue.Data (base v) (large Z R) X where
  fair := fair v
  cap i hi := (Nat.le_succ i).trans (s.interval i hi).1
  prime _ h := (mem_low.mp h).1
  high _ _ _ h := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
  split _ _ := Finset.disjoint_left.mpr fun _ hr h =>
    (not_lt.mpr (mem_low.mp hr).2.2) (mem_high.mp (Finset.mem_inter.mp h).2).2.1
  localLow := by
    intro i hi j hj r hr
    rcases Finset.mem_union.mp hr with h|h
    · obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
      exact successor (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hl).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hu).1)
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
    have hh := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors
      (Finset.mem_inter.mp hu).1)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hl).1)).symm
    have hx : Nat.ModEq r (j-1+1) (i-1+1) := hh.add_right 1
    rwa [Nat.sub_add_cancel (s.prime j hj).pos,Nat.sub_add_cancel (s.prime i hi).pos] at hx
  localHigh := by
    intro i _ j _ r hr
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp hr
    exact successor (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hl).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hu).1)

end BPSW.PrimeDraw

#check @BPSW.PrimeDraw.point
#check @BPSW.PrimeDraw.base
#check @BPSW.PrimeDraw.fair
#check @BPSW.PrimeDraw.cover
#check @BPSW.PrimeDraw.source
#check @BPSW.PrimeDraw.data
#print axioms BPSW.PrimeDraw.point
#print axioms BPSW.PrimeDraw.base
#print axioms BPSW.PrimeDraw.fair
#print axioms BPSW.PrimeDraw.cover
#print axioms BPSW.PrimeDraw.source
#print axioms BPSW.PrimeDraw.data
