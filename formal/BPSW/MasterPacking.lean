import BPSW.MasterFibre

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterPacking

open MasterLower MasterEnergy MasterStages MasterFibre

variable {γ ι H : Type*} [CommGroup H] {F : γ → Type*} [∀ t, CommGroup (F t)]

/-- Keep one common factor and just one factor per distinct tag. -/
noncomputable def evaluate (u : H →* ℂ) (v : ∀ t, F t →* ℂ) (T : Finset γ) :
    (H × (∀ t : ↥T, F t.val)) →* ℂ where
  toFun x := u x.1 * ∏ t : ↥T, v t.val (x.2 t)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

noncomputable def encode (T : Finset γ) (t : ↥T) (a : H) (b : F t.val) :
    H × (∀ t : ↥T, F t.val) :=
  (a, Pi.mulSingle t b)

theorem evaluate_encode (u : H →* ℂ) (v : ∀ t, F t →* ℂ) (T : Finset γ)
    (t : ↥T) (a : H) (b : F t.val) :
    evaluate u v T (encode T t a b) = u a * v t.val b := by
  change u a * (∏ i : ↥T, v i.val ((encode T t a b).2 i)) = _
  rw [Finset.prod_eq_single t]
  · simp [encode]
  · intro j _ hj
    simp [encode, hj]
  · simp

omit [CommGroup H] [∀ t, CommGroup (F t)] in
theorem size_le [Fintype H] [∀ t, Fintype (F t)] {s R : ℕ} (T : Finset γ)
    (hT : T.card ≤ s) (hR : 0 < R) (hF : ∀ t, Fintype.card (F t) ≤ R) :
    Fintype.card (H × (∀ t : ↥T, F t.val)) ≤ Fintype.card H * R ^ s := by
  rw [Fintype.card_prod, Fintype.card_pi]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _i : ↥T, R := Finset.prod_le_prod' fun t _ => hF t.val
    _ = R ^ T.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hR hT

variable {α β G : Type*} [CommGroup G] [Fintype G] [Fintype ι]

/-- From records available after arbitrary earlier deletions, extract
a lower bound on the same large character set used by MasterUpper.
The extra factors indexed by tags cost at most R per stage. -/
theorem count_of_available [Fintype H] [∀ t, Fintype (F t)]
    (b : ι → G) (high full : α → Finset β) (tag : α → γ) (valid : α → Prop)
    (χ : α → AddChar (Additive G) ℂ) (c : α → ℂ)
    (u : ι → H →* ℂ) (v : ι → ∀ t, F t →* ℂ) (a : α → H) (q : ∀ i, F (tag i))
    {K : β → Type*} [∀ p, CommGroup (K p)] (π : ∀ p, AddChar (Additive G) ℂ →* K p)
    {B D m r s d R : ℕ} {E : ℝ} (hR : 0 < R) (hF : ∀ t, Fintype.card (F t) ≤ R)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hpool : ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X)
    (hord : ∀ i, valid i → ∀ p ∈ high i, d ≤ orderOf (π p (χ i)))
    (hzero : ∀ i, valid i → ∀ p ∉ full i, π p (χ i) = 1)
    (hc : ∀ i, valid i → ‖c i‖ = 1)
    (huv : ∀ i, valid i → ∀ j, ‖u j (a i) * v j (tag i) (q i)‖ = 1)
    (herr : ∀ i, valid i →
      (∑ j, ‖c i * χ i (Additive.ofMul (b j)) * (u j (a i) * v j (tag i) (q i)) - 1‖) ≤ E)
    (hsmall : 4 * (d : ℝ) * (((r*s : ℕ) : ℝ) * E) ≤ Fintype.card ι) :
    d ^ (r * s) ≤ (Fintype.card H * R ^ s) *
      (Finset.univ.filter fun ψ : AddChar (Additive G) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b ψ‖).card := by
  obtain ⟨i, p, T, hT, hi, hp⟩ :=
    exists_stages high full tag valid hB hD hbin hpool
  let η (l : Fin (r*s)) := encode T ⟨tag (i l), (hi l).2.1⟩ (a (i l)) (q (i l))
  let V (j : ι) := evaluate (u j) (v j) T
  have he (l : Fin (r*s)) (j : ι) :
      V j (η l) = u j (a (i l)) * v j (tag (i l)) (q (i l)) :=
    evaluate_encode (u j) (v j) T ⟨tag (i l), (hi l).2.1⟩ (a (i l)) (q (i l))
  have hs : 4 * (d : ℝ) * (∑ l, ∑ j,
      ‖c (i l) * χ (i l) (Additive.ofMul (b j)) * V j (η l) - 1‖) ≤ Fintype.card ι := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsmall
    simp_rw [he]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
      (Finset.sum_le_sum (s := Finset.univ) fun l _ => herr (i l) (hi l).1)
  obtain ⟨h⟩ := of_rows b V (fun l => χ (i l)) η (fun l => c (i l))
    (fun l => hc _ (hi l).1) (fun l j => by rw [he]; exact huv _ (hi l).1 j)
    (K := fun l => K (p l)) (fun l => π (p l))
    (fun l => hord _ (hi l).1 _ (hi l).2.2)
    (fun l l' hlt => hzero _ (hi l').1 _ (hp l l' hlt)) hs
  exact (pivot_count_le b h).trans (Nat.mul_le_mul_right _ (size_le (H := H) T hT hR hF))

end BPSW.MasterPacking

#check @BPSW.MasterPacking.evaluate_encode
#print axioms BPSW.MasterPacking.evaluate_encode
#check @BPSW.MasterPacking.size_le
#print axioms BPSW.MasterPacking.size_le
#check @BPSW.MasterPacking.count_of_available
#print axioms BPSW.MasterPacking.count_of_available
