import BPSW.TestExceptional
import BPSW.TestProjected

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.JointBernoulli Real
open BPSW.TestCoupling BPSW.TestExceptional BPSW.TestConcentration

namespace BPSW.TestPure

variable {ι β δ κ γ : Type*} [Fintype ι] {M : Finset β} {x : ℕ}

private theorem union_le (p : β → ℝ) (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (A B C : Finset β → Finset β → Prop) [DecidableRel A]
    (he : ∀ a b, C a b ↔ A a b ∨ B a b) {X Y : ℝ}
    (hA : (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if A a b then 1 else 0)) ≤ X)
    (hB : (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if B a b then 1 else 0)) ≤ Y) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if C a b then 1 else 0)) ≤ X + Y := by
  refine le_trans ?_ (add_le_add hA hB)
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (MasterBernoulli.positive hp a ha) (MasterBernoulli.positive hp b hb))
  by_cases a' : A a b <;> by_cases b' : B a b <;> norm_num [he,a',b']

variable [Nonempty ι] [Fintype δ] [Fintype κ]

/-- The arithmetic content remaining for a good pair is deterministic.
The pool is chosen before observing a tuple. For every word in this
pool each test power must have a sufficiently large active modulus. -/
def pool (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ) (t : δ → ι → ℂ)
    (q : ℕ) (F G L : ℝ) (a c : Finset β) {s : ℕ} (T : Finset (Fin s → ι)) : Prop :=
  ∃ W : Finset (δ × Word), (W.card : ℝ) ≤ L ∧
    (∀ y ∈ W, ∀ j : ℕ, 0 < j → j < q →
      (∀ p ∈ active l.S y.2 j, l.tag p ∈ a ∪ c) ∧
      F ≤ (modulus (active l.S y.2 j) : ℝ) ∧ (modulus (active l.S y.2 j) : ℝ) ≤ G) ∧
    ∀ v ∈ T, ∃ y ∈ W, ∃ w : ℂ, ∀ k, (q : ℝ) * ‖readWord l u (t y.1) y.2 (v k) - w‖ ≤ 1 / 20

variable {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ} {s : ℕ}

theorem rare (H : Packed M p labels E A (s + 1) ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (r : (Fin (s + 1) → ι) → Finset β → γ) (V : (Fin (s + 1) → ι) → Finset γ)
    (hv : ∀ u, ∀ a ∈ completions M labels E A u, r u a ∈ V u)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ u, ((V u).card : ℝ) ≤ K)
    (l : Labels M)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ x) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (u : ∀ p : ℕ, ι → (ZMod p)ˣ) (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (t : δ → ι → ℂ) (ht : ∀ d i, ‖t d i‖ = 1)
    {q : ℕ} (hq : 0 < q) (hmax : 1000 * log q ≤ log x)
    {F G : ℝ} (hF : 0 < F) (v : κ → Window x) (hwin : ∀ k, F ≤ (v k).F)
    (hcover : ∀ m : ℝ, F ≤ m → m ≤ G → ∃ k, (v k).F ≤ m ∧ m ≤ 2 * (v k).F)
    {η L : ℝ} (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hi : ∀ i ∈ l.S.image l.tag, p i ≤ η) (k e : ℕ)
    (hpools : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset,
      ¬ ((a ∩ l.S.image l.tag).card ≤ k ∧ e ≤ ((a ∩ l.S.image l.tag) ∩ c).card) →
        pool l u t q F G L a c (matched M labels E A r a c)) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤ 8 ^ (2 * (s + 1)) * K *
      (L * (4 / (q : ℝ)) ^ s + (2 ^ k * η ^ e +
        (Fintype.card δ : ℝ) * (q * (Fintype.card κ : ℝ)) * F ^ (-68 / 100 : ℝ))) := by
  let common (a c : Finset β) := (a ∩ l.S.image l.tag).card ≤ k ∧
    e ≤ ((a ∩ l.S.image l.tag) ∩ c).card
  have hb := TestProjected.projected M p H.prob hη (l.S.image l.tag)
    (Finset.image_subset_iff.mpr l.mem) hi k e
  have hc := TestExceptional.rare l p H.prob hsmall b hinj hprime hx hpop
    u hu t ht hq hmax hF v hwin hcover
  have hd := union_le p H.prob common (exceptional l u t q F G)
    (fun a c => common a c ∨ exceptional l u t q F G a c) (fun _ _ => Iff.rfl) hb hc
  refine TestPower.rare H hR hρ hrate r V hv hk hK
    (fun a c => common a c ∨ exceptional l u t q F G a c) hL hd hq ?_
  intro a ha c hcm hnot
  obtain ⟨W,hw,hy,hv'⟩ := hpools a ha c hcm (fun h => hnot (Or.inl h))
  let f (y : δ × Word) := readWord l u (t y.1) y.2
  refine ⟨W.image f, (Nat.cast_le.mpr Finset.card_image_le).trans hw, ?_, ?_, ?_⟩
  · intro z hz i
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    unfold f readWord
    rw [norm_mul, ht, one_mul, norm_prod]
    exact Finset.prod_eq_one fun p _ => (y.2 p).norm_apply _
  · intro z hz j hj hjq
    obtain ⟨y,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,hl,hg⟩ := hy y hm j hj hjq
    exact small l u t (fun h => hnot (Or.inr h)) y.1 y.2 j hj hjq hs hl hg
  · intro v' hm
    obtain ⟨y,hmem,he⟩ := hv' v' hm
    exact ⟨f y,Finset.mem_image_of_mem f hmem,he⟩

end BPSW.TestPure

#check @BPSW.TestPure.rare
#print axioms BPSW.TestPure.rare
