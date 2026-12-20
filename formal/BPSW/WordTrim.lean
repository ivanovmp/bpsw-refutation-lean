import BPSW.TestWindow
import BPSW.WordCut
import BPSW.WordRare
import BPSW.TestRms

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.PrimitiveCrt BPSW.TestSpectrum BPSW.TestExceptional
open BPSW.TestPacking BPSW.WordDraw BPSW.TestConcentration BPSW.WordLabels

namespace BPSW.WordTrim

variable {ι β δ : Type*} [Fintype ι] {M : Finset β} {s : ℕ}

structure Draw (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (labels : ι → Finset β) (E : Finset (Finset β))
    (p : β → ℝ) (s X L q e k h m D d : ℕ) (H ρ R : ℝ) where
  B : Finset β → Finset ι
  C : Finset β → Finset ι
  z : Finset β → Word
  twist : Finset β → δ
  subset : E ⊆ M.powerset
  prob : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1
  induced : ∀ a ∈ E, ∀ i ∈ B a, labels i ⊆ a
  marginal : ∀ a ∈ E, ∀ i ∈ B a, (∏ r ∈ labels i, p r) = ρ
  width : ∀ i, (labels i).card ≤ d
  degree : ∀ a ∈ E, ∀ r, ((B a).filter fun i => r ∈ labels i).card ≤ D
  sub : ∀ a ∈ E, B a ⊆ C a
  size : ∀ a ∈ E, (high l a).card ≤ k
  off : ∀ a ∈ E, ∀ r ∉ high l a, z a r = 1
  cap : ∀ a ∈ E, (↑(∏ r ∈ high l a, orderOf (z a r)) : ℝ) ≤ H
  top : H < (L : ℝ) ^ (m+1)
  gap : ∀ a ∈ E, ∀ j : ℕ, 0 < j → j < q →
    L ^ (s*d) * X ^ h * (∏ r ∈ high l a, Nat.gcd (r - 1) j) * X ^ e <
      ∏ r ∈ high l a, orderOf (z a r)
  rms : ∀ a ∈ E, R + (s : ℝ) * (1 + d * (D : ℝ)) + (m : ℝ) * D +
    1600 * (q : ℝ) ^ 2 * (∑ i ∈ C a, ‖1 - readWord l u (t (twist a)) (z a) i‖ ^ 2) ≤
      (B a).card

variable {l : Labels M} {u : ∀ p : ℕ, ι → (ZMod p)ˣ}
    {t : δ → ι → ℂ} {labels : ι → Finset β} {E : Finset (Finset β)}
    {p : β → ℝ} {X L q e k h m D d : ℕ} {H ρ R : ℝ}

/-- The two cuts only affect points eligible to witness the small
deviation. The second moment is still taken on the whole sample C. -/
theorem trim (P : Draw l u t labels E p s X L q e k h m D d H ρ R)
    (hL : 0 < L) (hR : 0 ≤ R) :
    ∃ A, Packed M p labels E A s ρ R ∧
      Nonempty (Witness l u t labels A E X L q e k h (s*d) H) := by
  let V (a : Finset β) := (P.B a).filter fun i =>
    ∀ r ∈ high l (labels i), orderOf (P.z a r) ≤ L
  let f (a : Finset β) := readWord l u (t (P.twist a)) (P.z a)
  let A (a : Finset β) := TestRms.core (V a) (f a) 1 (2 * q)
  have vs (a) : V a ⊆ P.B a := Finset.filter_subset _ _
  have sub (a) : A a ⊆ P.B a := (Finset.filter_subset _ _).trans (vs a)
  refine ⟨A, ⟨P.subset,P.prob,fun a ha i hi => P.induced a ha i (sub a hi),
    fun a ha i hi => P.marginal a ha i (sub a hi),?_⟩,
    ⟨⟨P.twist,P.z,P.size,P.off,?_,P.cap,P.gap,?_⟩⟩⟩
  · intro a ha
    have hdeg (r) : ((A a).filter fun i => r ∈ labels i).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (sub a))).trans (P.degree a ha r)
    apply many _ _ (fun i _ => P.width i) hdeg hR
    have hl := TestRms.loss ((vs a).trans (P.sub a ha)) (f a) 1 (2 * q)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hl
    have hh := P.rms a ha
    have htop : (∏ r ∈ high l a, orderOf (P.z a r)) < L ^ (m+1) := by
      exact_mod_cast (P.cap a ha).trans_lt P.top
    have hb : (P.B a).card ≤ (V a).card + m * D := by
      exact WordCut.card_low_of_product_lt l a (P.z a) (P.B a) labels hL htop
        (P.induced a ha) (fun r _ => P.degree a ha r)
    have hb' : ((P.B a).card : ℝ) ≤ (V a).card + (m : ℝ) * D := by exact_mod_cast hb
    simp only [f, norm_sub_rev (1 : ℂ)] at hh hl
    unfold A
    unfold f
    linarith only [hb',hh,hl]
  · intro a _ i hi
    have hm : i ∈ V a := (Finset.mem_filter.mp hi).1
    exact (Finset.mem_filter.mp hm).2
  · intro a _ i hi
    have hh := (Finset.mem_filter.mp hi).2
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    unfold f at hh
    linarith only [hh]

variable [Fintype δ] [Div δ] [Nonempty ι] {w : ℕ}
open Real BPSW.JointBernoulli BPSW.TestForcing

/-- Single-range bound after performing the angular and order cuts
and constructing all dyadic conductor windows. -/
theorem rare (P : Draw l u t labels E p (s + 1) X L q e k h m D d H ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (ht : ∀ d i, ‖t d i‖ = 1) (hdiv : ∀ i j, t (i / j) = t i / t j)
    (hw : 0 < w) (hX : 1 < X) (hL : 0 < L) (hH : 0 ≤ H)
    (hs : ∀ r ∈ l.S, w ≤ r ∧ r ≤ X)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ X) (hpop : 93 * log X ≤ 100 * log (Fintype.card ι))
    (hu : ∀ r ∈ l.S, ∀ i, (u r i : ZMod r) = b i)
    (hq : 0 < q) (hmax : 1000 * log q ≤ log X)
    (j : ℕ) {F : ℝ} (hf : F = ↑(w ^ (e + 1) : ℕ))
    (hlower : 100 * log 2 ≤ log F / 3) (hsep : 100 * log X ≤ log F)
    (hcap : 23 * log ((2 : ℝ) ^ j * F) / (10 * log X) + 1 ≤ (X : ℝ) ^ (1 / 200 : ℝ))
    (hbig : (↑(X ^ (k + k) : ℕ) : ℝ) ≤ 2 ^ j * F)

    {η : ℝ} (hη : 0 ≤ η) (hi : ∀ i ∈ l.S.image l.tag, p i ≤ η) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤ 8 ^ (2 * (s + 1)) * (↑((L ^ 2) ^ ((s+1)*d) : ℕ) : ℝ) *
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ (k + k)) * (4 / (q : ℝ)) ^ s +
      (2 ^ k * η ^ (h + 1) + (Fintype.card δ : ℝ) * (q * (↑(j+1 : ℕ) : ℝ)) *
        F ^ (-68 / 100 : ℝ))) := by
  obtain ⟨A,hP,⟨W⟩⟩ := trim P hL hR.le
  have hn (v : Fin (s + 1) → ι) : (high l (required labels v)).card ≤ (s + 1)*d :=
    WordCut.card_required l labels v (fun i => (card_high_le l _).trans (P.width _))
  have hf' : 1 ≤ F := by rw [hf]; exact_mod_cast (show 1 ≤ w ^ (e+1) from pow_pos hw _)
  obtain ⟨v,hv,hh⟩ := TestWindow.exists_dyadic hX hf' hlower hsep j hcap
  have hv' (i) : F ≤ (v i).F := by
    rw [hv]
    exact le_mul_of_one_le_left (zero_le_one.trans hf') (one_le_pow₀ (by norm_num))
  subst F
  have he := WordRare.rare hP W hR hρ hrate ht hdiv hw (by omega) hL hH hs hn
    hsmall b hinj hprime hx hpop hu hq hmax v hv'
    (fun z hz hz' => hh z hz (hz'.trans hbig)) hη hi
  rwa [Fintype.card_fin] at he

end BPSW.WordTrim

#check @BPSW.WordTrim.trim
#check @BPSW.WordTrim.rare
#print axioms BPSW.WordTrim.trim
#print axioms BPSW.WordTrim.rare
