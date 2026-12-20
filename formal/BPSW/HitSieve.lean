import BPSW.OldPrimeList
import BPSW.CutSample

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.NegFifteenClass BPSW.NegFifteenSupport BPSW.OldProjection
open BPSW.LocalImage BPSW.OldPowerImage BPSW.MasterCrt

namespace BPSW.HitSieve

variable {d Q : ℕ} [NeZero d] [NeZero Q]
    {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    {r : ∀ a, ℕ → (ZMod (R a))ˣ} {T B F W : Finset ℕ}
    {u : ℕ → (ZMod d)ˣ} {v : ℕ → (ZMod Q)ˣ}
    {target E A L total Y k X : ℕ} {p ε cap : ℝ}

/-- The list may be prepared without knowing the survivors, the price
of the old class or its high coordinates on individual old primes. -/
def Lists (W T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (R : ℕ → ℕ)
    (target E A L total : ℕ) (S : Finset ℕ) (hS : Primes S) : Prop :=
  ∀ (m : ↥S → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ L^2 →
    let K := localImage (split hS).symm m
    (powerImage K E).index ≤ L^2 * Nat.card {z : (ZMod (modulus S))ˣ // z ^ E = 1} →
    ∀ g : oldGroup (ZMod d)ˣ K E, Odd (orderOf (g ^ A)) →
      (∃ J ⊆ W, (∏ i ∈ J, u i) = g.1) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U, Eligible W target a (R a) K E (g ^ A)

structure Bounds (d X Y k E A : ℕ) (cap p ε : ℝ) : Prop where
  hp : 0 < p
  hp1 : p ≤ 1
  hA : 0 < A
  hE : 0 < E
  he : 0 ≤ ε
  half : (A : ℝ)*p ≤ 1/2
  coll : 64 * A * cap * (p * (E : ℝ)^k)^2 ≤ 1
  hlog : ((A : ℝ) + 1) * Real.log (2 * ((d * (X * Y) : ℕ) : ℝ)) < p*ε/4

omit [NeZero d] in
theorem union_prob (b : Bounds d X Y k E A cap p ε) :
    0 < 1 - (1-p)^A ∧ 1 - (1-p)^A < 1 := by
  obtain ⟨hl,hu⟩ := OldPrimeList.union_bounds b.hp.le b.hp1 b.hA
  exact ⟨b.hp.trans_le hl,hu.trans_lt (b.half.trans_lt (by norm_num))⟩

theorem supply {S : Finset ℕ} (hS : Primes S) [NeZero (modulus S)]
    (v : ℕ → (ZMod (modulus S))ˣ) (b : Bounds d X Y k E A cap p ε)
    (hQ : modulus S ≤ X) (hB : B ⊆ W) (hcap : (B.card : ℝ) ≤ cap)
    (hes : ε ≤ B.card) (hs : 0 < B.card) (hY : 0 < Y)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ k ∧ R a ≤ Y)
    (hlift : ∀ a ∈ T, ∀ i ∈ W, (r a i : ZMod (R a)) = i)
    (hlists : Lists W T u R target E A L total S hS) :
    primeLists (split hS).symm B T u v R r target E A L total p (1 - (1-p)^A) ε := by
  have hd : 0 < d := NeZero.pos _
  have hq : 0 < modulus S := NeZero.pos _
  refine OldPrimeList.of_eligible (split hS).symm B T u v R r target E A L total k Y
    p _ ε b.he hes hs b.hp b.hp1 b.hA b.hE rfl b.half ?_ ?_ hrough
    (fun a ha i hi => hlift a ha i (hB hi)) ?_
  · refine le_trans ?_ b.coll
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity)) (sq_nonneg _)
  · refine lt_of_le_of_lt ?_ b.hlog
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Nat.mul_le_mul_left d (Nat.mul_le_mul_right Y hQ))) (by norm_num))) (by positivity)
  · intro m hm hmL K hindex g hodd hrep
    obtain ⟨J,hJ,hg⟩ := hrep
    have hu : (∏ i ∈ J, u i) = g.1 := by
      rw [← hg]
      exact (map_prod (MonoidHom.fst _ _) (labels K E u v) J).symm
    obtain ⟨U,hU,hn,he⟩ := hlists m hm hmL hindex g hodd ⟨J,hJ.trans hB,hu⟩
    refine ⟨U,hU,hn,fun a ha => ?_⟩
    have hh := he a ha
    exact ⟨fun hin => hh.outside (hB hin),hh.prime,hh.paid,hh.lift,hh.split⟩

end BPSW.HitSieve

#check @BPSW.HitSieve.union_prob
#check @BPSW.HitSieve.supply
#print axioms BPSW.HitSieve.union_prob
#print axioms BPSW.HitSieve.supply
