import BPSW.SieveClass
import BPSW.SieveSquares

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SievePaid BPSW.SieveLift BPSW.SieveClass
open BPSW.NegFifteenClass BPSW.NegFifteenFullNeighbours BPSW.OldProjection
open BPSW.OldPowerImage BPSW.HitSieve

namespace BPSW.SieveLists

variable {S W T : Finset ℕ} {a b d Q A E z t Y L total : ℕ} {R : ℕ → ℕ}

noncomputable def tags (T : Finset ℕ) (b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ)
    (x : (ZMod Q)ˣ) := T.filter fun a => Allowed a b d z A H x

/-- Only one lower bound for the union of allowed residue classes
is needed. No lower bound is required for an individual class. -/
def Lower (T : Finset ℕ) (d Q z E A L total Y : ℕ) : Prop :=
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod Q)ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod Q)ˣ // y^E = 1} →
    ∀ x : (ZMod Q)ˣ, (total : ℝ) + 2 * ((Y : ℝ) + 1) / z ≤ (tags T b d z A H x).card

theorem lists [NeZero d] (hS : Primes S) (hd : small ∣ d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (ht : Residues t) (ht2 : t^2 ≡ 1 [MOD d])
    (hE : 0 < E) (hdiv : E ∣ A) (hA : 60 ∣ A)
    (hp : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ a ∉ W)
    (hz : 2 ≤ z) (hR : ∀ a ∈ T, R a = SieveSplit.rough (a^2-1) z)
    (h : Lower T d (modulus S) z E A L total Y) (u : ℕ → (ZMod d)ˣ) :
    Lists W T u R t E A L total S hS := by
  intro m _ _ K hindex g _ _
  obtain ⟨b,hb,hres,hs,he⟩ := SievePaid.lift hd ht ht2 g.1 hA
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (powerImage K E) g.2
  have hh : powers (powerImage K E) E := by
    intro y hy
    obtain ⟨w,_,hw⟩ := (mem_powerImage_iff K E y).mp hy
    exact ⟨w,hw⟩
  let V := tags T b d z A (powerImage K E) x
  let B := SieveSquares.bad T z
  have hv : V ⊆ T := Finset.filter_subset _ _
  have hn := h b hb hres hs (powerImage K E) hh hindex x
  have hB := SieveSquares.bound T z Y hz (fun a ha =>
    ⟨lt_trans (by decide : 1 < 13) (hT a ha).1,(hT a ha).2.1⟩)
  have hn' : total + B.card ≤ V.card := by
    exact_mod_cast (add_le_add (le_refl (total : ℝ)) hB).trans hn
  refine ⟨V \ B,Finset.sdiff_subset.trans hv,?_,?_⟩
  · have hs' := Finset.le_card_sdiff B V
    omega
  · intro a ha
    obtain ⟨hv',hb'⟩ := Finset.mem_sdiff.mp ha
    have haT := hv hv'
    obtain ⟨h13,_,hout⟩ := hT a haT
    rw [hR a haT]
    refine eligible hS (NeZero.pos d) hd hc hodd hE hdiv hp g hx hs hres he
      (Finset.mem_filter.mp hv').2 hout h13 ?_
    intro p hpr hlarge hdvd
    exact hb' (Finset.mem_filter.mpr ⟨haT,p,hpr,hlarge,hdvd⟩)

end BPSW.SieveLists

#check @BPSW.SieveLists.lists
#print axioms BPSW.SieveLists.lists
