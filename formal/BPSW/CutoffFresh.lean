import BPSW.CutoffFiber

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.CutoffFiber

namespace BPSW.CutoffFresh

variable {L Q D : ℕ} {S : Finset (Grid D L)}

def clear (p : ℕ) (I : Finset (Fin D)) (S : Finset (Grid D L)) :=
  S.filter fun x => ∀ j ∈ I, ¬p ∣ res (x j)

def front (P : Finset ℕ) (S : Finset (Grid D L)) :=
  S.filter fun x => ∀ p ∈ P, ∀ i, ¬p ∣ res (x i)

theorem local_clear {p : ℕ} {I : Finset (Fin D)} {i : Fin D}
    (hs : Stable Q S) (hi : i ∉ I) : Local Q (clear p I S) i := by
  intro x hx y hy he
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs i x hx y hy he, fun j hj => ?_⟩
  rw [hy j (by rintro rfl; exact hi hj)]
  exact hp j hj

theorem stable_front {P : Finset ℕ} (hs : Stable Q S) :
    Stable (Q * ∏ p ∈ P, p) (front P S) := by
  intro i x hx y hy he
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨(hs i).weaken (dvd_mul_right _ _) x hx y hy he, ?_⟩
  intro p h j
  by_cases hj : j = i
  · subst j
    have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) h) Q
    exact mt (he p hd).mpr (hp p h i)
  rw [hy _ hj]
  exact hp p h j

variable [NeZero L]

theorem single (hl : 1 < L) (hQ : Q ∣ L) {p : ℕ} (hp : p ∣ L)
    (hc : Q.Coprime p) (hs : Stable Q S) (I : Finset (Fin D)) :
    ((clear p I S).card:ℝ) = S.card * (1 - 1/(p.totient:ℝ))^I.card := by
  induction I using Finset.induction_on with
  | empty => simp [clear]
  | @insert i I hi ih =>
    have he : clear p (insert i I) S = (clear p I S).filter fun x => ¬p ∣ res (x i) := by
      ext x
      simp only [clear,Finset.mem_filter,Finset.forall_mem_insert]
      tauto
    have h := Finset.card_filter_add_card_filter_not (s := clear p I S)
      (fun x => p ∣ res (x i))
    have hh := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_add,ratio hl hQ hp hc (local_clear hs hi),ih] at hh
    rw [he,Finset.card_insert_of_notMem hi,pow_succ]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

theorem many (hl : 1 < L) (P : Finset ℕ) (hd : (Q * ∏ p ∈ P, p) ∣ L)
    (hp : ∀ p ∈ P, p.Prime ∧ Q.Coprime p) (hs : Stable Q S) :
    ((front P S).card:ℝ) = S.card * ∏ p ∈ P, (1 - 1/(p.totient:ℝ))^D := by
  induction P using Finset.induction_on with
  | empty => simp [front]
  | @insert p P h ih =>
    have he : front (insert p P) S = clear p Finset.univ (front P S) := by
      ext x
      simp only [clear,front,Finset.mem_filter,Finset.forall_mem_insert,Finset.mem_univ,
        forall_const]
      tauto
    have hh := hp p (Finset.mem_insert_self _ _)
    have ht (r) (hr : r ∈ P) := hp r (Finset.mem_insert_of_mem hr)
    have hc : (Q * ∏ r ∈ P, r).Coprime p := by
      refine hh.2.mul_left (Nat.coprime_prod_left_iff.mpr fun r hr => ?_)
      exact (Nat.coprime_primes (ht r hr).1 hh.1).mpr (by rintro rfl; exact h hr)
    rw [Finset.prod_insert h,mul_left_comm] at hd
    have hm := (dvd_mul_left _ p).trans hd
    rw [he,single hl hm ((dvd_mul_right _ _).trans hd) hc (stable_front hs),
      Finset.card_univ,Fintype.card_fin,ih hm ht,Finset.prod_insert h]
    ring

end BPSW.CutoffFresh

#check @BPSW.CutoffFresh.local_clear
#check @BPSW.CutoffFresh.stable_front
#check @BPSW.CutoffFresh.single
#check @BPSW.CutoffFresh.many
#print axioms BPSW.CutoffFresh.local_clear
#print axioms BPSW.CutoffFresh.stable_front
#print axioms BPSW.CutoffFresh.single
#print axioms BPSW.CutoffFresh.many
