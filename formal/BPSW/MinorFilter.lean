import BPSW.MinorEnd

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFilter


open BPSW.MinorEnd BPSW.MinorCount

structure Menu (ι κ τ : Type) where
  picks : Finset κ
  first : κ → ℕ
  den : ℕ
  pairs : ι → Finset (ℕ × ℕ)
  top : ι → τ → ℕ
  wt : τ → ℝ
  scale : ι → ℕ

abbrev Probe := ℕ → ℕ → Prop
def probe (x s : ℕ) : Probe := fun j Q => MinorProbe.Bad j 1 Q x s

variable {ι κ τ : Type} [Fintype ι] [Fintype τ] (A : Menu ι κ τ)
def shift (i : ι) (t : τ) (p : ℕ × ℕ) := (p.2-p.1)*A.top i t

noncomputable def omegaSum (i : ι) (f : Probe) : ℝ :=
  ∑ t, A.wt t * ∑ p ∈ A.pairs i, if f (shift A i t p) (A.scale i) then (1:ℝ) else 0

def OK (f : Probe) : Prop :=
  (∀ q ∈ A.picks, ¬ f (A.first q) A.den) ∧ ∀ i, omegaSum A i f ≤ 1

noncomputable def bill (f : Probe) : ℝ :=
  (∑ q ∈ A.picks, if f (A.first q) A.den then (1:ℝ) else 0) + ∑ i, omegaSum A i f

structure Legal (W : ℕ) : Prop where
  fst : ∀ q ∈ A.picks, 0 < A.first q ∧ A.first q ≤ W
  pos : 0 < A.den
  snd : ∀ i t, ∀ p ∈ A.pairs i, 0 < shift A i t p ∧ shift A i t p ≤ W
  size : ∀ i, 0 < A.scale i
  nonneg : ∀ t, 0 ≤ A.wt t
  mass : (∑ t, A.wt t) = 1

noncomputable def price : ℝ := (A.picks.card:ℝ)*(4/A.den) +
  ∑ i, ((A.pairs i).card:ℝ)*(4/A.scale i)

variable {W : ℕ}

theorem reject (h : Legal A W) (f : Probe) :
    (if OK A f then (0:ℝ) else 1) ≤ bill A f := by
  have hn (i : ι) : 0 ≤ omegaSum A i f := Finset.sum_nonneg fun t _ =>
    mul_nonneg (h.nonneg t) (Finset.sum_nonneg fun p _ => by split <;> simp)
  have h1 (q : κ) : 0 ≤ (if f (A.first q) A.den then (1:ℝ) else 0) := by split <;> simp
  have h2 := Finset.sum_nonneg (s:=A.picks) (fun q _ => h1 q)
  have h3 := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hn i)
  unfold bill
  split
  · exact add_nonneg h2 h3
  next hbad =>
    unfold OK at hbad
    by_cases hp : ∀ q ∈ A.picks, ¬ f (A.first q) A.den
    · have hnot : ¬ ∀ i, omegaSum A i f ≤ 1 := fun hh => hbad ⟨hp,hh⟩
      push Not at hnot
      obtain ⟨i,hi⟩ := hnot
      exact hi.le.trans ((Finset.single_le_sum (fun j _ => hn j)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left h2))
    push Not at hp
    obtain ⟨q,hq,hf⟩ := hp
    have hh := Finset.single_le_sum (fun t _ => h1 t) hq
    rw [if_pos hf] at hh
    exact hh.trans (le_add_of_nonneg_right h3)

private theorem menu_charge {E : Finset Pair} {x s : Pair → ℕ} {C : ℝ}
    (hp : Price E x s W C) {α : Type} (S : Finset α) (j : α → ℕ)
    (hj : ∀ a ∈ S, 0 < j a ∧ j a ≤ W) {Q : ℕ} (hQ : 0 < Q) :
    (∑ p ∈ E, ∑ a ∈ S, if probe (x p) (s p) (j a) Q then (1:ℝ) else 0) ≤
      C * ((S.card:ℝ)*(4/Q)) := by
  rw [Finset.sum_comm]
  refine le_trans (b:=∑ _a ∈ S, C * (4/(Q:ℝ))) (Finset.sum_le_sum fun a ha => ?_) ?_
  · have hh := hp (j a) 1 Q (hj a ha).1 (hj a ha).2 hQ
    rw [Nat.cast_one,mul_one] at hh
    refine le_trans ?_ hh
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : MinorProbe.Bad (j a) 1 Q (x p) (s p) <;> simp [probe,h]
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]

theorem charge (h : Legal A W) {E : Finset Pair} {x s : Pair → ℕ} {C : ℝ}
    (hp : Price E x s W C) :
    (∑ p ∈ E, bill A (probe (x p) (s p))) ≤ C * price A := by
  unfold bill price
  rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  refine add_le_add (menu_charge hp _ _ h.fst h.pos) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold omegaSum
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ t, A.wt t * (C * (((A.pairs i).card:ℝ)*(4/A.scale i))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (menu_charge hp _ _ (h.snd i t) (h.size i)) (h.nonneg t)
    _ = _ := by rw [← Finset.sum_mul,h.mass,one_mul]

theorem allowed (h : Legal A W) {b : ℕ} (he : price A ≤ 1/(b:ℝ)^218) :
    Allowed b W (fun x s => OK A (probe x s)) := by
  intro E x s C hc hp
  refine (Finset.sum_le_sum (s:=E) (fun p _ => reject A h (probe (x p) (s p)))).trans ?_
  exact (charge A h hp).trans ((mul_le_mul_of_nonneg_left he hc).trans_eq
    (by rw [← mul_div_assoc,mul_one]))

end BPSW.MinorFilter

#check @BPSW.MinorFilter.reject
#check @BPSW.MinorFilter.charge
#check @BPSW.MinorFilter.allowed
#print axioms BPSW.MinorFilter.reject
#print axioms BPSW.MinorFilter.charge
#print axioms BPSW.MinorFilter.allowed
