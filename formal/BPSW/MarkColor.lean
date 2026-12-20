import BPSW.MarkEuler

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open BPSW.MarkEuler BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkColor

def part (x y c : ℕ) : Finset ℕ :=
  (band x y).filter (fun p => p % 6 = c)

theorem mem_part {x y c p : ℕ} : p ∈ part x y c ↔ p ∈ band x y ∧ p % 6 = c :=
  Finset.mem_filter

private theorem residue {p : ℕ} (hp : p.Prime) (hlarge : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hn2 : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h
    · omega
    · omega
  have hn3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h
    · omega
    · omega
  rw [Nat.dvd_iff_mod_eq_zero] at hn2 hn3
  omega

private theorem large {x y p : ℕ} (hx : 4 ≤ x) (hp : p ∈ band x y) : 5 ≤ p := by
  have hpx := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  omega

theorem split {x y : ℕ} (hx : 4 ≤ x) :
    Disjoint (part x y 1) (part x y 5) ∧ part x y 1 ∪ part x y 5 = band x y := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro p h1 h5
    have h1' := (mem_part.mp h1).2
    have h5' := (mem_part.mp h5).2
    omega
  · ext p
    rw [Finset.mem_union, mem_part, mem_part]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩)
      · exact hp
      · exact hp
    · intro hp
      rcases residue (Finset.mem_filter.mp hp).2 (large hx hp) with h1 | h5
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h5⟩

private theorem model_limits {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    0 ≤ model S inv ∧ model S inv ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ S) : (0:ℝ) ≤ 1 - inv p ∧ 1 - inv p ≤ 1 := by
    have hp5 : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
    have hp0 : (0:ℝ) ≤ p := by linarith
    unfold inv
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hp0),
      sub_le_self _ (div_nonneg zero_le_one hp0)⟩
  unfold model
  refine ⟨Finset.prod_nonneg (fun p hp => (h p hp).1), ?_⟩
  calc
    _ ≤ ∏ _p ∈ S, (1:ℝ) :=
      Finset.prod_le_prod (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)
    _ = 1 := Finset.prod_const_one

theorem choose {x y : ℕ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
      let S := part x y c
      S ⊆ band x y ∧ (∀ p ∈ S, p % 6 = c) ∧
      MassClass.V y / MassClass.V x ≤ model S inv ∧
      (model S inv)^2 ≤ MassClass.V y / MassClass.V x ∧
      (MarkModel.E S)^2 ≤ MassClass.V y / MassClass.V x := by
  obtain ⟨hd, hu⟩ := split (y := y) hx
  let R := MassClass.V y / MassClass.V x
  let A := model (part x y 1) inv
  let B := model (part x y 5) inv
  have hR : R = A * B := calc
    _ = model (band x y) inv := (ratio (by omega : 2 ≤ x) hxy).symm
    _ = model (part x y 1 ∪ part x y 5) inv :=
      congrArg (fun S => model S inv) hu.symm
    _ = _ := by
      unfold A B model
      exact Finset.prod_union hd
  have hlarge (c : ℕ) : ∀ p ∈ part x y c, 5 ≤ p := fun p hp => large hx (mem_part.mp hp).1
  have hA := model_limits (hlarge 1)
  have hB := model_limits (hlarge 5)
  have finish (c : ℕ) (hc : c = 1 ∨ c = 5)
      (hl : R ≤ model (part x y c) inv) (hh : (model (part x y c) inv)^2 ≤ R) :
      ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
        let S := part x y c
        S ⊆ band x y ∧ (∀ p ∈ S, p % 6 = c) ∧ R ≤ model S inv ∧
        (model S inv)^2 ≤ R ∧ (MarkModel.E S)^2 ≤ R := by
    refine ⟨c, hc, fun p hp => (mem_part.mp hp).1, fun p hp => (mem_part.mp hp).2, hl, hh, ?_⟩
    have he := E_le (S := part x y c) (fun p hp => (show 2 ≤ 5 by decide).trans (hlarge c p hp))
    exact (pow_le_pow_left₀ (MarkModel.E_nonneg (hlarge c)) he 2).trans hh
  by_cases hab : A ≤ B
  · refine finish 1 (Or.inl rfl) ?_ ?_
    · rw [hR]
      exact mul_le_of_le_one_right hA.1 hB.2
    · rw [hR, pow_two]
      exact mul_le_mul_of_nonneg_left hab hA.1
  · refine finish 5 (Or.inr rfl) ?_ ?_
    · rw [hR]
      exact mul_le_of_le_one_left hB.1 hA.2
    · rw [hR, pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hab) hB.1

end BPSW.MarkColor

#check @BPSW.MarkColor.mem_part
#check @BPSW.MarkColor.split
#check @BPSW.MarkColor.choose
#print axioms BPSW.MarkColor.mem_part
#print axioms BPSW.MarkColor.split
#print axioms BPSW.MarkColor.choose
