import BPSW.MixMarkov

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli

namespace BPSW.MixPair

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

/-- This event already quantifies over all admissible cuts, and
is independent of the two characters on the paid and label groups. -/
def close (z : ℕ → ℂ) (a : Finset β) : Prop :=
  ∃ c : Cut P a, (∑ i ∈ c.C.image P.b, ‖z i - 1‖ ^ 2) ≤ 4 * c.δ

def means (z : ℕ → ℂ) (j : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < j →
    ‖∑ i, z (P.b i) ^ k‖ ≤ (Fintype.card ι : ℝ) / (j : ℝ) ^ 2

theorem rare (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) {j : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (h : means P z j) :
    chance M P.p (close P z) ≤ (8 * 32 ^ P.s) / (j : ℝ) ^ P.s := by
  let E := M.powerset.filter (close P z)
  have hc (a) (ha : a ∈ E) := (Finset.mem_filter.mp ha).2
  let c (a) (ha : a ∈ E) := Classical.choose (hc a ha)
  let B (a : Finset β) := if ha : a ∈ E then (c a ha).B else ∅
  let C (a : Finset β) := if ha : a ∈ E then (c a ha).C else ∅
  unfold chance
  rw [le_div_iff₀ (by positivity)]
  refine TestRms.rare M P.p P.labels E B C (fun _ => 1) (Finset.filter_subset _ _)
    P.prob ?_ ?_ P.hR P.hρ P.rate ?_ (D := P.width) (L := P.D)
    (fun _ _ i _ => P.hwid i) ?_ (fun i => z (P.b i)) (fun i => hz _) hj h ?_
  · intro a ha
    simpa only [B,C,dif_pos ha] using (c a ha).sub
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).induced
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).marginal
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).degree
  · intro a ha
    simp only [B,C,dif_pos ha]
    have he : (∑ i ∈ (c a ha).C.image P.b, ‖z i - 1‖ ^ 2) ≤ 4 * (c a ha).δ :=
      Classical.choose_spec (hc a ha)
    rw [Finset.sum_image P.inj.injOn] at he
    have hh := (c a ha).room
    have hm : (j : ℝ)^2 ≤ (P.qmax : ℝ)^2 := by gcongr
    have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 400 * (j : ℝ)^2)
    have h2 := mul_le_mul_of_nonneg_right hm (c a ha).positive
    have h3 : 0 ≤ (P.m : ℝ) * P.D := by positivity
    linarith only [h1,h2,h3,hh]

variable {R : ℕ → ℕ} (r : ∀ a, ℕ → (ZMod (R a))ˣ)

noncomputable def ratio {a b : ℕ} (χ : Ch (R a)) (μ : Ch (R b)) (i : ℕ) :=
  χ (Additive.ofMul (r a i)) / μ (Additive.ofMul (r b i))

theorem ratio_norm {a b : ℕ} (χ : Ch (R a)) (μ : Ch (R b)) (i : ℕ) :
    ‖ratio r χ μ i‖ = 1 := by
  rw [ratio,norm_div,AddChar.norm_apply,AddChar.norm_apply,div_one]

noncomputable def bucket (R : ℕ → ℕ) (J j a : ℕ) :=
  Finset.univ.filter fun χ : Ch (R a) => min (orderOf χ) J = j

/-- The diagonal and exceptional conductors are accounted for separately.
This set only charges ratios with small power means. -/
noncomputable def pairs (T : Finset ℕ) (J j : ℕ) (a : Finset β) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ =>
    ∃ χ : Ch (R ab.1), χ ∈ bucket R J j ab.1 ∧ ∃ μ : Ch (R ab.2), μ ∈ bucket R J j ab.2 ∧
      means P (ratio r (a := ab.1) (b := ab.2) χ μ) j ∧ close P (ratio r (a := ab.1) (b := ab.2) χ μ) a

theorem price_one (T : Finset ℕ) {J j C : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (hc : ∀ a ∈ T, (bucket R J j a).card ≤ C)
    (ab : ℕ × ℕ) (hab : ab ∈ T ×ˢ T) :
    chance M P.p (fun a => ab ∈ pairs P r T J j a) ≤
      ((C : ℝ) * C) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s) := by
  let V := bucket R J j ab.1 ×ˢ bucket R J j ab.2
  let I := V.filter (fun v => means P (ratio r v.1 v.2) j)
  have hc' : I.card ≤ C * C := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    unfold V
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hc _ (Finset.mem_product.mp hab).1) (hc _ (Finset.mem_product.mp hab).2)
  refine le_trans (MixMarkov.union P.prob I _ (fun v => close P (ratio r v.1 v.2))
    ?_ (fun v hv => rare P _ (ratio_norm r v.1 v.2) hj hmax (Finset.mem_filter.mp hv).2)) ?_
  · intro a ha he
    obtain ⟨χ,hχ,μ,hμ,hz,hclose⟩ := (Finset.mem_filter.mp he).2
    exact ⟨(χ,μ),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hχ,hμ⟩,hz⟩,hclose⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

theorem price (T : Finset ℕ) {J j C : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (hc : ∀ a ∈ T, (bucket R J j a).card ≤ C) {t : ℝ} (ht : 0 < t) :
    chance M P.p (fun a => t ≤ (pairs P r T J j a).card) ≤
      ((T.card : ℝ) * T.card) * (((C : ℝ) * C) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s)) / t := by
  have he := MixMarkov.count P.prob (T ×ˢ T) (pairs P r T J j)
    (fun _ _ => Finset.filter_subset _ _) (price_one P r T hj hmax hc) ht
  rwa [Finset.card_product,Nat.cast_mul] at he

end BPSW.MixPair

#check @BPSW.MixPair.rare
#check @BPSW.MixPair.ratio_norm
#check @BPSW.MixPair.price_one
#check @BPSW.MixPair.price
#print axioms BPSW.MixPair.rare
#print axioms BPSW.MixPair.ratio_norm
#print axioms BPSW.MixPair.price_one
#print axioms BPSW.MixPair.price
