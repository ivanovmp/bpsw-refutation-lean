import BPSW.MasterRecord
import BPSW.NegFifteenPositions

set_option Elab.async false
set_option maxHeartbeats 440000
open scoped BigOperators Classical
namespace BPSW.MasterTag

open MasterRestriction MasterRecord NegFifteenPositions NegFifteenSupport
open OldQuotient LocalPrescription

variable {W d P Q : ℕ} {R : ℕ → ℕ} {ι : Type} [Fintype ι]

/-- The arithmetic data saying how this retained subproduct sits in
the two fixed moduli. The full set includes all retained main labels. -/
structure Placement (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (v : ℕ → (ZMod P)ˣ) (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι) where
  left : (ZMod W)ˣ →* (ZMod Q)ˣ
  right : (ZMod P)ˣ →* (ZMod Q)ˣ
  full : Finset ℕ
  inj : Function.Injective j
  size : full.card ≤ D
  sub : full ⊆ sel
  avoid : ∀ p ∈ X, p ∉ full
  keep : ∀ i ∉ I, j i ∈ full
  axis_eq : ∀ i ∉ I, left.comp (α (j i)) = axis ρ i
  off : ∀ p ∉ full, left.comp (α p) = 1
  points : ∀ k ∈ F, y k = left (b k) * right (v k)

theorem tag_of_support (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι)
    [∀ i, NeZero (j i)]
    (pl : Placement F b v α j ρ y X sel D I)
    (B : Finset ℕ) (hF : F ⊆ B)
    {δ e : ℝ} {x t l H a : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * δ ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (ZMod (j i))ˣ ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + I.card - 1) ≤ H)
    (hs : supported ρ B u y (r a) δ H) :
    tags F b u v r α t e X D l sel a := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ :=
    prefix_positions ρ B F hF I u y (r a) he hscale hx ht hcard hH hs
  let S := (Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ I
  let w : Word W d P R := ⟨S.image j, pl.full, a, pull pl.left ν, (ψ, pull pl.right ν), χ⟩
  have hsub : w.high ⊆ pl.full := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact pl.keep i (Finset.mem_sdiff.mp hi).2
  have hsize : l ≤ w.high.card := by
    change l ≤ (S.image j).card
    rw [Finset.card_image_of_injective S pl.inj]
    exact hbig
  refine ⟨w, ⟨⟨?_, ?_, ?_⟩, rfl, hsub, pl.size, pl.avoid, hsize⟩, hsub.trans pl.sub⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hi
    change t ≤ orderOf (restrictChar (α (j i)) (pull pl.left ν))
    rw [restrict_eq j ρ pl.left α ν i (pl.axis_eq i hn)]
    exact (Finset.mem_filter.mp hh).2
  · intro p hp
    exact restrict_one pl.left (α p) ν (pl.off p hp)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hnear
    intro k hk
    change ‖pull pl.left ν (Additive.ofMul (b k)) *
      (ψ (Additive.ofMul (u k)) * pull pl.right ν (Additive.ofMul (v k)) *
        χ (Additive.ofMul (r a k))) - 1‖ = _
    rw [pl.points k hk, split_eval]
    congr 2
    ac_rfl

end BPSW.MasterTag
#check @BPSW.MasterTag.tag_of_support
#print axioms BPSW.MasterTag.tag_of_support
