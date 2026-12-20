import BPSW.WordRatio
import BPSW.WordCount

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional

namespace BPSW.WordPool

variable {ι β δ : Type*} {M : Finset β} {s : ℕ}

/-- The two completed witnesses on a single tuple. F contains the forced
prime labels only. The log-order constraints are written as integer products. -/
structure Pair (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (a b : Finset ℕ) (X L q e : ℕ) (H : ℝ)
    (v : Fin s → ι) where
  F : Finset ℕ
  sub : F ⊆ l.S
  d : δ
  d' : δ
  x : Word
  y : Word
  first : ∀ p ∉ a ∪ F, x p = 1
  second : ∀ p ∉ b ∪ F, y p = 1
  same : ∀ p ∈ F, x p = y p
  low : ∀ p ∈ F, orderOf (x p) ≤ L
  cap : (↑(∏ p ∈ a ∪ F, orderOf (x p)) : ℝ) ≤ H
  cap' : (↑(∏ p ∈ b ∪ F, orderOf (y p)) : ℝ) ≤ H
  gap : ∀ j : ℕ, 0 < j → j < q →
    L ^ F.card * X ^ (a ∩ b).card * (∏ p ∈ a ∪ F, Nat.gcd (p - 1) j) *
      X ^ e < ∏ p ∈ a ∪ F, orderOf (x p)
  hit : ∀ k, (q : ℝ) * ‖readWord l u (t d) x (v k) - 1‖ ≤ 1 / 40
  hit' : ∀ k, (q : ℝ) * ‖readWord l u (t d') y (v k) - 1‖ ≤ 1 / 40

variable [Fintype δ] [Div δ]

/-- The cover is the image of the matched tuples. All its powers retain
enough active labels and all its words are counted on a single fixed set. -/
theorem build (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (ht : ∀ d i, ‖t d i‖ = 1)
    (hdiv : ∀ i j, t (i / j) = t i / t j)
    (A B : Finset β) (a b : Finset ℕ) (hab : a ∪ b ⊆ l.S)
    (htags : ∀ p ∈ a ∪ b, l.tag p ∈ A ∪ B)
    {w X L q e k : ℕ} (hw : 0 < w) (hX : 0 < X) (hL : 0 < L)
    (hs : ∀ p ∈ l.S, w ≤ p ∧ p ≤ X)
    {H : ℝ} (hH : 0 ≤ H) (T : Finset (Fin s → ι))
    (pairs : ∀ v ∈ T, Nonempty (Pair l u t a b X L q e H v))
    (hsize : T.Nonempty → (a ∪ b).card ≤ k) :
    TestPure.pool l u t q (↑(w ^ (e + 1) : ℕ)) (↑(X ^ k : ℕ))
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ k)) A B T := by
  let f (v : T) := Classical.choice (pairs v.val v.property)
  let z (v : T) := (f v).x / (f v).y
  let y (v : T) := ((f v).d / (f v).d', z v)
  let W := Finset.univ.image y
  let Z := Finset.univ.image z
  have hoff : ∀ χ ∈ Z, ∀ i ∉ a ∪ b, χ i = 1 := by
    intro χ hχ
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hχ
    exact WordRatio.off a b (f v).F _ _ (f v).first (f v).second (f v).same
  have hz : (Z.card : ℝ) ≤ (H ^ 2) ^ 3 * (2 : ℝ) ^ k := by
    rcases T.eq_empty_or_nonempty with hem | hn
    · have he : Z = ∅ := by
        ext χ
        constructor
        · intro hm
          obtain ⟨v,_,_⟩ := Finset.mem_image.mp hm
          have hv : v.val ∈ T := v.property
          exact (Finset.notMem_empty _ (show v.val ∈ (∅ : Finset (Fin s → ι)) from by simpa only [hem] using hv)).elim
        · simp
      rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
    have hc : ∀ χ ∈ Z, (↑(∏ i ∈ a ∪ b, orderOf (χ i)) : ℝ) ≤ H ^ 2 := by
      intro χ hχ
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hχ
      have hh := Nat.cast_le (α := ℝ) |>.mpr
        (WordRatio.order_le a b (f v).F _ _ (f v).first (f v).second)
      rw [Nat.cast_mul] at hh
      rw [sq]
      exact hh.trans (mul_le_mul (f v).cap (f v).cap' (by positivity) hH)
    exact (WordCount.sparse _ (fun p hp => l.prime p (hab hp)) Z hoff (sq_nonneg _) hc).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hsize hn)) (by positivity))
  refine ⟨W, ?_, ?_, ?_⟩
  · have sub : W ⊆ Finset.univ ×ˢ Z := by
      intro g hg
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem z hv⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_product, Finset.card_univ] at hc
    exact (show (W.card : ℝ) ≤ Fintype.card δ * (Z.card : ℝ) by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))
  · intro g hg j hj hjq
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hg
    have sub : active l.S (z v) j ⊆ a ∪ b :=
      WordPower.subset _ a b (f v).F _ _ (f v).first (f v).second (f v).same j
    have hlo := WordPower.many l.S a b (f v).F l.prime
      (Finset.union_subset (Finset.subset_union_left.trans hab) (f v).sub)
      (f v).x (f v).y (f v).second hX hL (fun p hp => (hs p hp).2)
      (f v).low j e ((f v).gap j hj hjq)
    have hhi := (Finset.card_le_card sub).trans (hsize ⟨v.val,v.property⟩)
    obtain ⟨h₁,h₂⟩ := WordPower.span l.S (active l.S (z v) j) (sub.trans hab) hw hX hs hlo hhi
    exact ⟨fun p hp => htags p (sub hp), Nat.cast_le.mpr h₁, Nat.cast_le.mpr h₂⟩
  · intro v hv
    let i : T := ⟨v,hv⟩
    refine ⟨y i,Finset.mem_image_of_mem y (Finset.mem_univ _),1,?_⟩
    intro k
    change (q : ℝ) * ‖readWord l u (t ((f i).d / (f i).d')) ((f i).x / (f i).y) (v k) - 1‖ ≤ _
    rw [hdiv]
    refine (mul_le_mul_of_nonneg_left (WordRatio.near _ _ _ _ _ _ (ht _) _) (Nat.cast_nonneg q)).trans ?_
    rw [mul_add]
    exact (add_le_add ((f i).hit k) ((f i).hit' k)).trans (by norm_num)

end BPSW.WordPool

#check @BPSW.WordPool.build
#print axioms BPSW.WordPool.build
