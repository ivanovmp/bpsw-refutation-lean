import BPSW.ScoreClass

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask
open BPSW.ScoreClass BPSW.ShortJoin BPSW.ShortPair BPSW.PrimeInput BPSW.ScoreMiddle

namespace BPSW.ScoreError

variable {F V R S : Finset ℕ} {w : ℕ → ℝ} {M z r Q : ℕ} {E : ℕ → ℝ}

def boxes (S : Finset ℕ) (Q : ℕ) := S.powerset.filter fun V => modulus V ≤ Q

structure Control (F : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ) (Q : ℕ) (E : ℕ → ℝ) : Prop where
  hp : Primes S
  hs : ∀ q ∈ S, 5 ≤ q
  pos : ∀ V ∈ boxes S Q, 0 ≤ E (modulus V)
  dist : ∀ V ∈ boxes S Q, Dist F w (modulus V) (E (modulus V))

theorem mem_box : V ∈ boxes S Q ↔ V ⊆ S ∧ modulus V ≤ Q := by
  simp [boxes]

noncomputable def budget (S : Finset ℕ) (Q : ℕ) (E : ℕ → ℝ) :=
  ∑ V ∈ boxes S Q, (2:ℝ)^V.card * E (modulus V)

noncomputable def due (S : Finset ℕ) (Q : ℕ) (E : ℕ → ℝ) (r : ℕ) :=
  ∑ V ∈ boxes S Q with r ∈ V, E (modulus V)

noncomputable def err (F : Finset ℕ) (w : ℕ → ℝ) (R : Finset ℕ) (U : Family) :=
  ∑ u ∈ F, w u * (eval U (hit R (u+1)) - eval U (mask R u))

noncomputable def mark (F : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) (U : Family) :=
  ∑ u ∈ F, w u * ((if r ∣ u+2 then eval U (hit ∅ (u+1)) else 0) -
    eval U (strike r u) / (r.totient:ℝ))

theorem plain (h : Control F w S Q E) (a : Pack S M z) (hm : M ≤ Q) (R : Finset ℕ) :
    err F w R a.U ≤ budget S Q E := by
  have hh (V) (hv : V ∈ a.U) : V ∈ boxes S Q :=
    mem_box.mpr ⟨a.iu V hv,(a.lu V hv).trans hm⟩
  simp only [err,eval,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ V ∈ a.U, (2:ℝ)^V.card * E (modulus V)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hv => hh _ hv)
      (fun V hv _ => mul_nonneg (by positivity) (h.pos _ hv)))
  refine Finset.sum_le_sum fun V hv => ?_
  have hi := a.iu V hv
  have hp : Primes V := fun q hq => h.hp q (hi hq)
  have he : Dist F w (1 * modulus V) (E (modulus V)) := by
    simpa using h.dist V (hh V hv)
  have hd := difference R hp (fun q hq => h.hs q (hi hq))
    (Nat.coprime_one_left _) (Nat.coprime_one_right 1)
    (fun u _ _ => Nat.coprime_one_right u) he
  have hc : cost R V ≤ (2:ℝ)^V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod <;> intro q _ <;> unfold half <;> split <;> norm_num
  apply le_trans (le_abs_self _)
  simpa using hd.trans (mul_le_mul_of_nonneg_right hc (h.pos _ (hh V hv)))

private theorem term (h : Control F w S Q E) (hr : r ∈ S)
    (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime r) (hi : V ⊆ S) (hm : r * modulus V ≤ Q) :
    (∑ u ∈ F, w u * ((if r ∣ u+2 then ∏ q ∈ V, -hit ∅ (u+1) q else 0) -
      (∏ q ∈ V, -strike r u q) / (r.totient:ℝ))) ≤
        if r ∉ V then E (modulus (insert r V)) else 0 := by
  have hp := h.hp r hr
  by_cases hn : r ∈ V
  · rw [if_neg (not_not.mpr hn)]
    refine Finset.sum_nonpos fun u _ => ?_
    have he : (∏ q ∈ V, -strike r u q) = 0 := Finset.prod_eq_zero hn (by simp [strike])
    rw [he,zero_div,sub_zero]
    split
    · rename_i hd
      have hh : ¬r ∣ u+1 :=
        fun hx => hp.not_dvd_one ((Nat.dvd_add_right hx).mp hd)
      rw [Finset.prod_eq_zero hn (by simp [hit,hh]),mul_zero]
    rw [mul_zero]
  have hid : modulus (insert r V) = r * modulus V := Finset.prod_insert hn
  have hg : insert r V ∈ boxes S Q :=
    mem_box.mpr ⟨Finset.insert_subset hr hi,hid.le.trans hm⟩
  have hh : Dist F w (r * modulus V) (E (modulus (insert r V))) := by
    rw [← hid]; exact h.dist _ hg
  have hpv : Primes V := fun q hq => h.hp q (hi hq)
  have hc : Nat.Coprime 2 r := (hp.coprime_iff_not_dvd.mpr (fun he => by
    have := Nat.le_of_dvd (by decide : 0 < 2) he
    have := h.hs r hr
    omega)).symm
  have hd := difference ∅ hpv (fun q hq => h.hs q (hi hq)) (prime_out hpv hp hn) hc hw hh
  have he (u) : (∏ q ∈ V, -strike r u q) = ∏ q ∈ V, -mask ∅ u q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [strike,if_neg (show q ≠ r from fun e => hn (e ▸ hq))]
  simp only [he,if_pos hn]
  exact (le_abs_self _).trans (by simpa [cost,half] using hd)

theorem marked_sum (h : Control F w S Q E) (a : Pack S M z)
    (hr : r ∈ S) (hm : r*M ≤ Q) (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime r) :
    mark F w r a.U ≤ due S Q E r := by
  let A := a.U.filter fun V => r ∉ V
  have he (u) : (if r ∣ u+2 then eval a.U (hit ∅ (u+1)) else 0) =
      ∑ V ∈ a.U, if r ∣ u+2 then ∏ q ∈ V, -hit ∅ (u+1) q else 0 := by
    by_cases hh : r ∣ u+2 <;> simp [eval,hh]
  simp only [mark,he]
  simp only [eval,Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ V ∈ A, E (modulus (insert r V))) ?_ ?_
  · unfold A
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun V hv => term h hr hw (a.iu _ hv)
      ((Nat.mul_le_mul_left _ (a.lu V hv)).trans hm)
  have hj : Set.InjOn (insert r) (A : Set (Finset ℕ)) := by
    intro V hv W hw' hh
    simpa [(Finset.mem_filter.mp hv).2,(Finset.mem_filter.mp hw').2]
      using congrArg (fun U : Finset ℕ => U.erase r) hh
  have hs : A.image (insert r) ⊆ (boxes S Q).filter fun V => r ∈ V := by
    intro U hu
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hv,hn⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨mem_box.mpr
      ⟨Finset.insert_subset hr (a.iu V hv),?_⟩,Finset.mem_insert_self _ _⟩
    rw [modulus,Finset.prod_insert hn]
    exact (Nat.mul_le_mul_left _ (a.lu V hv)).trans hm
  rw [← Finset.sum_image (f := fun V => E (modulus V)) hj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun V hv _ => h.pos _ (Finset.mem_filter.mp hv).1)

end BPSW.ScoreError

#check @BPSW.ScoreError.mem_box
#check @BPSW.ScoreError.plain
#check @BPSW.ScoreError.marked_sum
#print axioms BPSW.ScoreError.mem_box
#print axioms BPSW.ScoreError.plain
#print axioms BPSW.ScoreError.marked_sum
