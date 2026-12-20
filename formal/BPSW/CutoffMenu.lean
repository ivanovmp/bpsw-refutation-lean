import BPSW.CutoffRec

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffMarkov BPSW.CutoffModulus BPSW.CutoffStep
open BPSW.CutoffRec

namespace BPSW.CutoffMenu

structure Menu (J : ℕ) where
  L : ℕ
  hl : 1 < L
  n : Fin J → ℕ
  E : Fin J → ℕ
  pos : ∀ i, 0 < n i
  dvd : ∀ i, E i ∣ L
  small : ∀ i, ∀ a : ℕ, 0 < a → a ≤ 2^(n i) → a ∣ E i

variable {J D R A b : ℕ}

instance (s : Menu J) : NeZero s.L := ⟨(show 0 < s.L by have := s.hl; omega).ne'⟩

def bad (s : Menu J) (A : ℕ) (x : Fin D → ℕ) :=
  ∀ i, 2^(s.n i) < (∏ k, Nat.gcd (x k) (s.E i))^A

noncomputable def exceptional (s : Menu J) (A D : ℕ) :=
  (Finset.univ : Finset (Grid D s.L)).filter fun x => bad s A (res ∘ x)

def build (J : ℕ) (hb : 2 ≤ b) (hr : 0 < R) : Menu J where
  L := modulus (level b R J) (level b R J)
  hl := big le_rfl ((by omega : 1 ≤ b).trans (base hr J))
  n := fun i => level b R (i.val+1)
  E := fun i => modulus (level b R J) (level b R (i.val+1))
  pos := fun i => (by omega : 0 < b).trans_le (base hr _)
  dvd := fun i => divides _ (CutoffRec.mono hr i.isLt)
  small := fun i _ => covers (CutoffRec.mono hr i.isLt)

theorem bound (J : ℕ) (hb : 2 ≤ b) (hr : 0 < R) {τ : ℝ} (ht : 0 ≤ τ)
    (hs : 96 * (A:ℝ) * D ≤ τ * R) :
    let s := build J hb hr
    ((exceptional s A D).card:ℝ) ≤
      Fintype.card (Grid D s.L) * (τ + (1 - gain D R)^J) := by
  let s := build J hb hr
  let E := level b R J
  have he : 0 < E := (by omega : 0 < b).trans_le (base hr J)
  have hd : modulus E (level b R J) ∣ s.L := dvd_rfl
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (estimate s.hl hb hr he ht hs hd)
  intro x hx
  rw [mem_left]
  intro k hk h
  exact not_lt.mpr (integer (CutoffModulus.pos _ _) h)
    ((Finset.mem_filter.mp hx).2 ⟨k,hk⟩)

/-- The length is uniform in the lower threshold on every cutoff exponent. -/
theorem exists_menu (A D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∀ u : ℕ, ∃ s : Menu J, (∀ i, u ≤ s.n i) ∧
      ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε := by
  let τ := ε/2
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (96*(A:ℝ)*D/τ)
  have hr : 0 < R := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hR)
  have hs : 96*(A:ℝ)*D ≤ τ*R := by
    rw [mul_comm τ]
    exact ((div_lt_iff₀ ht).mp hR).le
  have hg := gain_pos D R
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one ht (sub_lt_self (1:ℝ) hg)
  have hh : τ + (1-gain D R)^(j+1) ≤ ε := by
    have hu := pow_le_pow_of_le_one (sub_nonneg.mpr (gain_le D R))
      (sub_le_self 1 hg.le) (Nat.le_succ j)
    change (1-gain D R)^(j+1) ≤ _ at hu
    unfold τ at *
    linarith only [hu,hj]
  refine ⟨j+1,Nat.succ_pos _,fun u => ?_⟩
  have hb : 2 ≤ u+2 := by omega
  exact ⟨build (j+1) hb hr,fun i => (Nat.le_add_right u 2).trans (base hr (i.val+1)),
    (bound (j+1) hb hr ht.le hs).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))⟩

end BPSW.CutoffMenu

#check @BPSW.CutoffMenu.build
#check @BPSW.CutoffMenu.bound
#check @BPSW.CutoffMenu.exists_menu
#print axioms BPSW.CutoffMenu.build
#print axioms BPSW.CutoffMenu.bound
#print axioms BPSW.CutoffMenu.exists_menu
