import BPSW.MinorArray
import BPSW.BandFamily
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice BPSW.MinorArray

namespace BPSW.MinorProb

noncomputable def V (I : Finset ℕ) (P : ℕ → Finset ℕ) :=
  ∏ i ∈ I, MarkHarmonic.mass (P i)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

noncomputable def prob (X : Arr I P m) := (1 : ℝ) / ((V I P)^m * (total X : ℝ))

def Valid (X : Arr I P m) (f g : Tags I P) : Prop :=
  MinorArray.Unique X ∧ (∀ i j, X j i ≠ f i) ∧ (∀ i j, X j i ≠ g i)

private noncomputable def coin (i : ↥I) (p : ↥(P i.val)) : ℝ :=
  (1 / (p.val : ℝ)) / MarkHarmonic.mass (P i.val)

private def coordinates :
    Arr I P m ≃ ((s : Fin m × ↥I) → ↥(P s.2.val)) where
  toFun X s := X s.1 s.2
  invFun x j i := x (j, i)
  left_inv X := rfl
  right_inv x := by funext s; cases s; rfl

private theorem prob_eq_prod (X : Arr I P m) :
    prob X = ∏ s : Fin m × ↥I, coin s.2 (X s.1 s.2) := by
  rw [Fintype.prod_prod_type]
  simp only [coin, div_div, Finset.prod_div_distrib, Finset.prod_const_one,
    Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, prob, V, total, TagChoice.product, Nat.cast_prod, mul_comm]
  rw [Finset.prod_coe_sort I (fun i : ℕ => MarkHarmonic.mass (P i))]

private theorem coin_nonneg {J b : ℕ} (h : Family J b I P) (i : ↥I) (p : ↥(P i.val)) :
    0 ≤ coin i p := by
  have hm := (h.size i i.property).1
  exact div_nonneg (by positivity) (zero_le_one.trans hm)

private theorem coin_sum {J b : ℕ} (h : Family J b I P) (i : ↥I) : (∑ p : ↥(P i.val), coin (P := P) i p) = 1 := by
  have hm := (h.size i i.property).1
  unfold coin
  rw [← Finset.sum_div, Finset.sum_coe_sort (P i.val) (fun p : ℕ => 1 / (p : ℝ))]
  exact div_self (ne_of_gt (zero_lt_one.trans_le hm))

private theorem coin_le {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (i : ↥I) (p : ↥(P i.val)) :
    coin i p ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hp : (Q : ℝ) ≤ p.val := by exact_mod_cast hmin i i.property p p.property
  have hm := (h.size i i.property).1
  unfold coin
  calc
    _ ≤ 1 / (p.val : ℝ) := div_le_self (by positivity) hm
    _ ≤ _ := one_div_le_one_div_of_le hQpos hp

private theorem pi_mass {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*} [∀ i, Fintype (β i)]
    (w : ∀ i, β i → ℝ) (hw : ∀ i, ∑ x, w i x = 1) :
    (∑ z : ∀ i, β i, ∏ i, w i (z i)) = 1 := by
  calc
    _ = ∑ z ∈ Fintype.piFinset (fun i => (Finset.univ : Finset (β i))), ∏ i, w i (z i) := by
      rw [Fintype.piFinset_univ]
    _ = ∏ i, ∑ x, w i x := (Finset.prod_univ_sum _ _).symm
    _ = 1 := by simp only [hw, Finset.prod_const_one]

private theorem fibre_le {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (w : ∀ i, β i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hmass : ∀ i, ∑ x, w i x = 1)
    (c : α) (F : (∀ j : {i // i ≠ c}, β j.val) → β c) {C : ℝ} (hC : ∀ x, w c x ≤ C) :
    (∑ z : ∀ i, β i, if z c = F (fun j => z j.val) then ∏ i, w i (z i) else 0) ≤ C := by
  let R := ∀ j : {i : α // i ≠ c}, β j.val
  let tail (Y : R) := ∏ j : {i : α // i ≠ c}, w j.val (Y j)
  let score (z : β c × R) := if z.1 = F z.2 then w c z.1 * tail z.2 else 0
  have hs (z : ∀ i, β i) :
      (∏ i, w i (z i)) = w c (z c) * tail (fun i => z i.val) := by
    change _ = _ * ∏ j : {i : α // i ≠ c}, w j.val (z j.val)
    rw [← Finset.prod_subtype (Finset.univ.erase c) (by simp) (fun i => w i (z i))]
    exact (Finset.mul_prod_erase Finset.univ (fun i => w i (z i)) (Finset.mem_univ c)).symm
  calc
    _ = ∑ z : β c × R, score z := by
      apply Fintype.sum_equiv (Equiv.piSplitAt c β)
      intro z
      rw [hs z]
      rfl
    _ = ∑ Y : R, w c (F Y) * tail Y := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro Y _
      simp [score]
    _ ≤ ∑ Y : R, C * tail Y :=
      Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun i _ => hw _ _)
    _ = C := by
      have htail : (∑ Y : R, tail Y) = 1 :=
        pi_mass (α := {i : α // i ≠ c}) (β := fun i => β i.val)
          (fun i x => w i.val x) (fun i => hmass i.val)
      rw [← Finset.mul_sum, htail, mul_one]

theorem mass {J b : ℕ} (h : Family J b I P) (m : ℕ) : (∑ X : Arr I P m, prob X) = 1 := by
  calc
    _ = ∑ z : (s : Fin m × ↥I) → ↥(P s.2.val), ∏ s, coin s.2 (z s) :=
      Fintype.sum_equiv (coordinates (I := I) (P := P) (m := m)) (fun X => prob X)
        (fun z => ∏ s : Fin m × ↥I, coin (P := P) s.2 (z s)) (fun X => prob_eq_prod X)
    _ = _ := pi_mass (α := Fin m × ↥I) (β := fun s => ↥(P s.2.val))
          (fun s => coin (P := P) s.2) (fun s => coin_sum h s.2)

private theorem event_le {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (s : Fin m × ↥I)
    (F : (∀ t : {x : Fin m × ↥I // x ≠ s}, ↥(P t.val.2.val)) → ↥(P s.2.val)) :
    (∑ X : Arr I P m, if X s.1 s.2 = F (fun t => X t.val.1 t.val.2) then prob X else 0)
      ≤ 1 / (Q : ℝ) := by
  calc
    _ = ∑ z : (t : Fin m × ↥I) → ↥(P t.2.val),
        if z s = F (fun t => z t.val) then ∏ t, coin t.2 (z t) else 0 := by
      apply Fintype.sum_equiv coordinates
      intro X
      rw [prob_eq_prod]
      rfl
    _ ≤ _ := fibre_le (α := Fin m × ↥I) (β := fun t => ↥(P t.2.val))
      (fun t => coin (P := P) t.2) (fun t => coin_nonneg h t.2)
      (fun t => coin_sum h t.2) s F (coin_le h hQ hmin s.2)

private abbrev BadIndex (I : Finset ℕ) (m : ℕ) :=
  (↥I × Fin m × Fin m) ⊕ ((↥I × Fin m) ⊕ (↥I × Fin m))

private def Bad (f g : Tags I P) : BadIndex I m → Arr I P m → Prop
  | .inl (i, j, k), X => j ≠ k ∧ X j i = X k i
  | .inr (.inl (i, j)), X => X j i = f i
  | .inr (.inr (i, j)), X => X j i = g i

private theorem exists_bad (X : Arr I P m) (f g : Tags I P) (hv : ¬ Valid X f g) :
    ∃ t, Bad f g t X := by
  by_contra h
  have hn (t : BadIndex I m) : ¬ Bad f g t X := fun he => h ⟨t, he⟩
  apply hv
  refine ⟨?_, ?_, ?_⟩
  · intro i j k he
    by_contra hjk
    exact hn (.inl (i, j, k)) ⟨hjk, he⟩
  · intro i j he
    exact hn (.inr (.inl (i, j))) he
  · intro i j he
    exact hn (.inr (.inr (i, j))) he

private theorem bad_le {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (f g : Tags I P) (t : BadIndex I m) :
    (∑ X : Arr I P m, if Bad f g t X then prob X else 0) ≤ 1 / (Q : ℝ) := by
  rcases t with ⟨i, j, k⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  · by_cases hjk : j = k
    · simp [Bad, hjk]
    · have hkj : (k, i) ≠ (j, i) := fun he => hjk (congrArg Prod.fst he).symm
      simpa only [Bad, ne_eq, not_false_eq_true, hjk, true_and] using
        (event_le h hQ hmin (j, i) (fun U => U ⟨(k, i), hkj⟩))
  · calc
      _ = ∑ X : Arr I P m, if X j i = f i then prob X else 0 := by
        exact Finset.sum_congr rfl fun X _ => by by_cases he : X j i = f i <;> simp [Bad, he]
      _ ≤ _ := event_le h hQ hmin (j, i) (fun _ => f i)
  · calc
      _ = ∑ X : Arr I P m, if X j i = g i then prob X else 0 := by
        exact Finset.sum_congr rfl fun X _ => by by_cases he : X j i = g i <;> simp [Bad, he]
      _ ≤ _ := event_le h hQ hmin (j, i) (fun _ => g i)

theorem loss {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (f g : Tags I P) :
    (∑ X : Arr I P m, if Valid X f g then 0 else prob X) ≤
      (J : ℝ) * ((m : ℝ)^2 + 2*m) / Q := by
  have nonneg (X : Arr I P m) : 0 ≤ prob X := by
    rw [prob_eq_prod]
    exact Finset.prod_nonneg fun s _ => coin_nonneg h s.2 _
  have hn (X : Arr I P m) (t : BadIndex I m) : 0 ≤ (if Bad f g t X then prob X else 0) := by
    split <;> first | exact nonneg X | exact le_rfl
  calc
    _ ≤ ∑ X : Arr I P m, ∑ t : BadIndex I m, if Bad f g t X then prob X else 0 := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hv : Valid X f g
      · rw [if_pos hv]
        exact Finset.sum_nonneg fun t _ => hn X t
      · obtain ⟨t, ht⟩ := exists_bad X f g hv
        rw [if_neg hv]
        simpa only [if_pos ht] using
          (Finset.single_le_sum (fun t _ => hn X t) (Finset.mem_univ t))
    _ = ∑ t : BadIndex I m, ∑ X : Arr I P m, if Bad f g t X then prob X else 0 := Finset.sum_comm
    _ ≤ ∑ _t : BadIndex I m, 1 / (Q : ℝ) :=
      Finset.sum_le_sum fun t _ => bad_le h hQ hmin f g t
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BadIndex, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, h.card, Nat.cast_add, Nat.cast_mul]
      ring

end BPSW.MinorProb

#check @BPSW.MinorProb.V
#check @BPSW.MinorProb.prob
#check @BPSW.MinorProb.Valid
#check @BPSW.MinorProb.mass
#check @BPSW.MinorProb.loss
#print axioms BPSW.MinorProb.mass
#print axioms BPSW.MinorProb.loss
