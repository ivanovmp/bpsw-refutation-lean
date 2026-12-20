import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith

set_option Elab.async false
open scoped BigOperators

namespace BPSW.ScoreEuler

private def supported (y : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun n => n.primeFactors ⊆ S)

private noncomputable def inv (n : ℕ) : ℝ := 1 / (n : ℝ)

private noncomputable def mass (y : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ supported y S, inv n

private theorem multiples (y : ℕ) (S : Finset ℕ) (p : ℕ) :
    (∑ n ∈ (supported y S).filter (fun n => p ∣ n), inv n) ≤ inv p * mass y S := by
  let V := (supported y S).filter (fun n => p ∣ n)
  have he (n : ℕ) (hn : n ∈ V) : p * (n/p) = n :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have hsub : V.image (fun n => n/p) ⊆ supported y S := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hI, hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hpos : 0 < n/p := by
      by_contra! hzero
      have h := he n hn
      rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at h
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpos, (Nat.div_le_self _ _).trans hhi⟩, ?_⟩
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hn).2)
      (by omega)).trans hs
  have hinj : Set.InjOn (fun n => n/p) (V : Set ℕ) := by
    intro m hm n hn h
    exact (he m hm).symm.trans ((congrArg (p * ·) h).trans (he n hn))
  rw [mass, Finset.mul_sum]
  refine Eq.trans_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => by unfold inv; positivity)
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro n hn
  unfold inv
  rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, he n hn]

private theorem step (y p : ℕ) (S : Finset ℕ) :
    (1 - inv p) * mass y (insert p S) ≤ mass y S := by
  have hsplit : (supported y (insert p S)).filter (fun n => ¬ p ∣ n) =
      (supported y S).filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [supported, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, hs⟩, hn⟩
      refine ⟨⟨hI, ?_⟩, hn⟩
      intro q hq
      rcases Finset.mem_insert.mp (hs hq) with rfl | hqS
      · exact (hn (Nat.mem_primeFactors.mp hq).2.1).elim
      · exact hqS
    · rintro ⟨⟨hI, hs⟩, hn⟩
      exact ⟨⟨hI, hs.trans (Finset.subset_insert p S)⟩, hn⟩
  have hp0 (q : ℕ) : 0 ≤ inv q := by unfold inv; positivity
  have hle :
      (∑ n ∈ (supported y (insert p S)).filter (fun n => ¬ p ∣ n), inv n) ≤ mass y S := by
    rw [hsplit, mass]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ => hp0 q)
  have hsum := Finset.sum_filter_add_sum_filter_not (supported y (insert p S)) (fun n => p ∣ n) inv
  have hmul := multiples y (insert p S) p
  change _ + _ = mass y (insert p S) at hsum
  rw [sub_mul, one_mul]
  linarith only [hmul, hle, hsum]

private theorem factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - inv p := by
  unfold inv
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos), one_mul]
  exact_mod_cast hp.one_le

private theorem prod_mass (y : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 - inv p)) * mass y S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have hsub : supported y ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hs⟩ := Finset.mem_filter.mp hn
      have hpos := (Finset.mem_Icc.mp hI).1
      have he := Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp hs)
      exact Finset.mem_singleton.mpr (he.resolve_left (by omega))
    rw [Finset.prod_empty, one_mul, mass]
    calc
      _ ≤ ∑ n ∈ ({1} : Finset ℕ), inv n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by unfold inv; positivity)
      _ = _ := by simp [inv]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, mul_comm (1 - inv p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step y p S)
      (Finset.prod_nonneg fun q hq => factor_nonneg (hp q (Finset.mem_insert_of_mem hq)))).trans
        (ih fun q hq => hp q (Finset.mem_insert_of_mem hq))

/-- The finite Euler product times the logarithm of the cutoff is at most one. -/
theorem bound (y : ℕ) :
    (∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - 1/(p : ℝ))) *
      Real.log ((y : ℝ) + 1) ≤ 1 := by
  let S := (Finset.Icc 1 y).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hfull : supported y S = Finset.Icc 1 y := by
    ext n
    refine Finset.mem_filter.trans ⟨fun h => h.1, fun hn => ⟨hn, ?_⟩⟩
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpp.one_le, (Nat.le_of_dvd hpos hd).trans (Finset.mem_Icc.mp hn).2⟩, hpp⟩
  have hsum : mass y S = (harmonic y : ℝ) := by
    rw [mass, hfull, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [inv, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hlog : Real.log ((y : ℝ) + 1) ≤ mass y S := by
    rw [hsum]
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic y
  have hprod : 0 ≤ ∏ p ∈ S, (1 - inv p) :=
    Finset.prod_nonneg fun p hp => factor_nonneg (hS p hp)
  exact (mul_le_mul_of_nonneg_left hlog hprod).trans (prod_mass y S hS)

end BPSW.ScoreEuler

#check @BPSW.ScoreEuler.bound
#print axioms BPSW.ScoreEuler.bound
