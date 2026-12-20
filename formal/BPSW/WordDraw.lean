import BPSW.WordLabels
import BPSW.WordPool

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional BPSW.WordLabels
open BPSW.TestPacking BPSW.TestCoupling BPSW.TestForcing

namespace BPSW.WordDraw

variable {ι β δ : Type*} [Fintype ι] {M : Finset β} {s : ℕ}

noncomputable def record (F : Finset ℕ) (z : Word) : Word :=
  fun p => if p ∈ F then z p else 1

structure Witness (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (labels : ι → Finset β)
    (A : Finset β → Finset ι) (E : Finset (Finset β))
    (X L q e k h n : ℕ) (H : ℝ) where
  d : Finset β → δ
  z : Finset β → Word
  size : ∀ a ∈ E, (high l a).card ≤ k
  off : ∀ a ∈ E, ∀ p ∉ high l a, z a p = 1
  low : ∀ a ∈ E, ∀ i ∈ A a, ∀ p ∈ high l (labels i), orderOf (z a p) ≤ L
  cap : ∀ a ∈ E, (↑(∏ p ∈ high l a, orderOf (z a p)) : ℝ) ≤ H
  gap : ∀ a ∈ E, ∀ j : ℕ, 0 < j → j < q →
    L ^ n * X ^ h * (∏ p ∈ high l a, Nat.gcd (p - 1) j) * X ^ e <
      ∏ p ∈ high l a, orderOf (z a p)
  hit : ∀ a ∈ E, ∀ i ∈ A a, (q : ℝ) * ‖readWord l u (t (d a)) (z a) i - 1‖ ≤ 1 / 40

variable {l : Labels M} {u : ∀ p : ℕ, ι → (ZMod p)ˣ}
    {t : δ → ι → ℂ} {labels : ι → Finset β}
    {A : Finset β → Finset ι} {E : Finset (Finset β)}
    {X L q e k h n : ℕ} {H : ℝ}

noncomputable def key (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (a : Finset β) : Word :=
  record (high l (required labels v)) (W.z (a ∪ required labels v))

theorem forced_low (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (a : Finset β) (ha : a ∈ completions M labels E A v) :
    ∀ p ∈ high l (required labels v), orderOf (W.z (a ∪ required labels v) p) ≤ L := by
  intro p hp
  obtain ⟨_,hea,htu⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs,hi⟩ := (mem_high l).mp hp
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact W.low _ hea _ ((Finset.mem_filter.mp htu).2.1 j) p ((mem_high l).mpr ⟨hs,hj⟩)

theorem keys (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (hL : 0 < L)
    (hn : (high l (required labels v)).card ≤ n) :
    ((completions M labels E A v).image (key W v)).card ≤ (L ^ 2) ^ n := by
  refine le_trans ?_ (Nat.pow_le_pow_right (pow_pos hL 2) hn)
  apply WordCount.records _ (fun p hp => l.prime p (high_subset l _ hp))
  · intro z hz p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    simp [key,record,hp]
  · intro z hz p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    simpa [key,record,hp] using forced_low W v a ha p hp

theorem pair (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (hL : 0 < L) (hX : 0 < X)
    (hn : (high l (required labels v)).card ≤ n)
    (a b : Finset β) (ha : a ∈ completions M labels E A v)
    (hb : b ∈ completions M labels E A v) (he : key W v a = key W v b)
    (hh : (high l a ∩ high l b).card ≤ h) :
    Nonempty (WordPool.Pair l u t (high l a) (high l b) X L q e H v) := by
  let F := high l (required labels v)
  let a' := a ∪ required labels v
  let b' := b ∪ required labels v
  obtain ⟨_,hea,hta⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,heb,htb⟩ := Finset.mem_filter.mp hb
  refine ⟨⟨F,high_subset _ _,W.d a',W.d b',W.z a',W.z b',?_,?_,?_,
    forced_low W v a ha,?_,?_,?_,?_,?_⟩⟩
  · simpa only [a',F,high_union] using W.off _ hea
  · simpa only [b',F,high_union] using W.off _ heb
  · intro p hp
    have hh' := congrFun he p
    unfold F at hp
    simpa [key,record,hp] using hh'
  · simpa only [a',F,high_union] using W.cap _ hea
  · simpa only [b',F,high_union] using W.cap _ heb
  · intro j hj hjq
    have hg := W.gap _ hea j hj hjq
    rw [high_union] at hg
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right hL hn) (Nat.pow_le_pow_right hX hh)))) hg
  · exact fun i => W.hit _ hea _ ((Finset.mem_filter.mp hta).2.1 i)
  · exact fun i => W.hit _ heb _ ((Finset.mem_filter.mp htb).2.1 i)

end BPSW.WordDraw

#check @BPSW.WordDraw.forced_low
#check @BPSW.WordDraw.keys
#check @BPSW.WordDraw.pair
#print axioms BPSW.WordDraw.forced_low
#print axioms BPSW.WordDraw.keys
#print axioms BPSW.WordDraw.pair
