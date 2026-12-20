import BPSW.WordDraw

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional BPSW.WordLabels
open BPSW.TestPacking BPSW.TestCoupling BPSW.TestForcing BPSW.WordDraw
open BPSW.TestConcentration BPSW.JointBernoulli Real

namespace BPSW.WordRare

variable {ι β δ : Type*} [Fintype ι] {M : Finset β} {s : ℕ}
    {l : Labels M} {u : ∀ p : ℕ, ι → (ZMod p)ˣ}
    {t : δ → ι → ℂ} {labels : ι → Finset β}
    {A : Finset β → Finset ι} {E : Finset (Finset β)}
    {X L q e k h n w : ℕ} {H : ℝ}

private theorem agree_elim {τ α γ : Type*} [Fintype τ] {C : τ → Finset α}
    {r : τ → α → γ} {a b : α} {v : τ} (h : v ∈ agree C r a b) :
    a ∈ C v ∧ b ∈ C v ∧ r v a = r v b := (Finset.mem_filter.mp h).2

private theorem cap (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (a : Finset β) (ha : a ∈ completions M labels E A v) :
    (high l a).card ≤ k :=
  (Finset.card_le_card ((high_mono l) (show a ⊆ a ∪ required labels v from Finset.subset_union_left))).trans (W.size _ (Finset.mem_filter.mp ha).2.1)

variable [Fintype δ] [Div δ]

theorem pools (W : Witness l u t labels A E X L q e k h n H)
    (ht : ∀ d i, ‖t d i‖ = 1) (hdiv : ∀ i j, t (i / j) = t i / t j)
    (hw : 0 < w) (hX : 0 < X) (hL : 0 < L) (hH : 0 ≤ H)
    (hs : ∀ p ∈ l.S, w ≤ p ∧ p ≤ X)
    (hn : ∀ v : Fin s → ι, (high l (required labels v)).card ≤ n)
    (a b : Finset β)
    (hbad : ¬ ((a ∩ l.S.image l.tag).card ≤ k ∧ h + 1 ≤ ((a ∩ l.S.image l.tag) ∩ b).card)) :
    TestPure.pool l u t q (↑(w ^ (e + 1) : ℕ)) (↑(X ^ (k + k) : ℕ))
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ (k + k))) a b
      (matched M labels E A (key W (s := s)) a b) := by
  have sub := Finset.union_subset (high_subset l a) (high_subset l b)
  have tags (p) (hp : p ∈ high l a ∪ high l b) : l.tag p ∈ a ∪ b := by
    rw [← high_union] at hp
    exact ((mem_high l).mp hp).2
  apply WordPool.build l u t ht hdiv a b (high l a) (high l b) sub tags hw hX hL hs hH
  · intro v hv
    obtain ⟨ha,hb,he⟩ := agree_elim hv
    have hka := cap W v a ha
    rw [← card_high l a, ← card_high_inter l a b] at hbad
    exact pair W v hL hX (hn v) a b ha hb he
      (Nat.le_of_not_gt fun h' => hbad ⟨hka,h'⟩)
  · rintro ⟨v,hv⟩
    obtain ⟨ha,hb,_⟩ := agree_elim hv
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (cap W v a ha) (cap W v b hb))

variable {κ : Type*} [Fintype κ] [Nonempty ι] {p : β → ℝ} {ρ R : ℝ}

/-- The probability bound for a single range of products of orders.
All choices of deletions, characters and eligible test points may depend
on the individual completed draw, before matching it with another. -/
theorem rare (P : Packed M p labels E A (s + 1) ρ R)
    (W : Witness l u t labels A E X L q e k h n H)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (ht : ∀ d i, ‖t d i‖ = 1) (hdiv : ∀ i j, t (i / j) = t i / t j)
    (hw : 0 < w) (hX : 0 < X) (hL : 0 < L) (hH : 0 ≤ H)
    (hs : ∀ r ∈ l.S, w ≤ r ∧ r ≤ X)
    (hn : ∀ v : Fin (s + 1) → ι, (high l (required labels v)).card ≤ n)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ X) (hpop : 93 * log X ≤ 100 * log (Fintype.card ι))
    (hu : ∀ r ∈ l.S, ∀ i, (u r i : ZMod r) = b i)
    (hq : 0 < q) (hmax : 1000 * log q ≤ log X)
    (v : κ → Window X) (hwin : ∀ i, (↑(w ^ (e + 1) : ℕ) : ℝ) ≤ (v i).F)
    (hcover : ∀ m : ℝ, ↑(w ^ (e + 1) : ℕ) ≤ m → m ≤ ↑(X ^ (k + k) : ℕ) →
      ∃ i, (v i).F ≤ m ∧ m ≤ 2 * (v i).F)
    {η : ℝ} (hη : 0 ≤ η) (hi : ∀ i ∈ l.S.image l.tag, p i ≤ η) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤ 8 ^ (2 * (s + 1)) * (↑((L ^ 2) ^ n : ℕ) : ℝ) *
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ (k + k)) * (4 / (q : ℝ)) ^ s +
      (2 ^ k * η ^ (h + 1) + (Fintype.card δ : ℝ) * (q * (Fintype.card κ : ℝ)) *
        (↑(w ^ (e + 1) : ℕ) : ℝ) ^ (-68 / 100 : ℝ))) := by
  let V (v : Fin (s + 1) → ι) := (completions M labels E A v).image (key W v)
  exact TestPure.rare P hR hρ hrate (key W) V
    (fun v _ ha => Finset.mem_image_of_mem (key W v) ha) (Nat.cast_nonneg _)
    (fun v => Nat.cast_le.mpr (keys W v hL (hn v))) l hsmall b hinj hprime hx hpop
    u hu t ht hq hmax (by positivity : 0 < (↑(w ^ (e + 1) : ℕ) : ℝ)) v hwin
    hcover hη (by positivity) hi k (h + 1)
    (fun a _ b _ => pools W ht hdiv hw hX hL hH hs hn a b)

end BPSW.WordRare

#check @BPSW.WordRare.pools
#check @BPSW.WordRare.rare
#print axioms BPSW.WordRare.pools
#print axioms BPSW.WordRare.rare
