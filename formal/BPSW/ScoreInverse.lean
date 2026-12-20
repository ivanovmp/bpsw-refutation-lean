import BPSW.ShortTruncate

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortLogMoment

namespace BPSW.ScoreInverse

variable {S : Finset ℕ} {y : ℕ}

noncomputable def euler (S : Finset ℕ) := ∏ p ∈ S, (1 - 1/(p:ℝ))
noncomputable def top (y : ℕ) := 4 * (1 + 48 * Real.log y)

theorem pos (hp : Primes S) : 0 < euler S :=
  Finset.prod_pos fun p h => sub_pos.mpr (by
    have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    rw [div_lt_iff₀ (by linarith),one_mul]
    exact hh)

theorem square (hp : Primes S) (hs : ∀ p ∈ S, p ≤ y) :
    (1:ℝ)/2 ≤ mass S * euler S := by
  let f (i : ℕ) := 1 - 1/((i:ℝ)+2)^2
  have hh (n : ℕ) : (∏ i ∈ Finset.range n, f i) =
      ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ,ih]
      unfold f
      push_cast
      field_simp
      ring
  have hg (p) (h : p ∈ S) : 2 ≤ p := (hp p h).two_le
  have he : mass S * euler S = ∏ i ∈ S.image (fun p => p-2), f i := by
    rw [mass,euler,← Finset.prod_mul_distrib,Finset.prod_image]
    · refine Finset.prod_congr rfl fun p h => ?_
      unfold f
      rw [Nat.cast_sub (hg p h),Nat.cast_ofNat,sub_add_cancel]
      ring
    intro p h q k hq
    have := hg p h
    have := hg q k
    dsimp at hq
    omega
  have hi : S.image (fun p => p-2) ⊆ Finset.range y := by
    intro i h
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (by have := hg p hp'; have := hs p hp'; omega)
  rw [he]
  refine le_trans (b := ∏ i ∈ Finset.range y, f i) ?_
    (Finset.prod_le_prod_of_subset_of_le_one hi ?_ (fun _ _ _ => sub_le_self _ (by positivity)))
  · rw [hh,le_div_iff₀ (by positivity)]
    linarith
  intro i _
  unfold f
  rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem lower (hy : 1 < y) (hp : Primes S) (hs : ∀ p ∈ S, p ≤ y) :
    1 ≤ top y * euler S := by
  have hh := mul_le_mul_of_nonneg_right (ShortTruncate.mertens hy hp hs) (pos hp).le
  have he := square hp hs
  unfold top
  linarith only [hh,he]

end BPSW.ScoreInverse

#check @BPSW.ScoreInverse.pos
#check @BPSW.ScoreInverse.square
#check @BPSW.ScoreInverse.lower
#print axioms BPSW.ScoreInverse.pos
#print axioms BPSW.ScoreInverse.square
#print axioms BPSW.ScoreInverse.lower
