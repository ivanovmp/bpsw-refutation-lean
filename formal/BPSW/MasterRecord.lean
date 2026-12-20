import BPSW.MasterShortage
import BPSW.MasterRestriction

set_option Elab.async false
set_option maxHeartbeats 440000
open scoped BigOperators Classical
namespace BPSW.MasterRecord

open NegFifteenClass LocalPrescription MasterRestriction MasterSupport MasterEnergy
open MasterShortage MasterThinning

abbrev Ch := NegFifteenClass.Char

structure Word (W d P : ℕ) (R : ℕ → ℕ) where
  high : Finset ℕ
  full : Finset ℕ
  tag : ℕ
  main : Ch W
  common : Ch d × Ch P
  extra : Ch (R tag)

variable {W d P : ℕ} {R : ℕ → ℕ}

noncomputable def readLast {m : ℕ} (x : (ZMod m)ˣ) : Ch m →* ℂ where
  toFun χ := χ (Additive.ofMul x)
  map_one' := rfl
  map_mul' _ _ := rfl

def valid (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (w : Word W d P R) : Prop :=
  (∀ p ∈ w.high, t ≤ orderOf (restrictChar (α p) w.main)) ∧
  (∀ p ∉ w.full, restrictChar (α p) w.main = 1) ∧
  (∑ j ∈ F, ‖w.main (Additive.ofMul (b j)) *
    (readPair u v j w.common * readLast (r w.tag j) w.extra) - 1‖) ≤ e

def tags (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (X : Finset ℕ) (D l : ℕ) (selected : Finset ℕ) (a : ℕ) : Prop :=
  ∃ w : Word W d P R, MasterSupport.Eligible Word.high Word.full Word.tag
    (valid F b u v r α t e) X D l a w ∧ w.high ⊆ selected

variable {Ω : Type*} [NeZero W]

/-- Shortage on the same prefix and the same three groups of characters
as in the one-prime construction. -/
theorem scarce_records (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    {B D m h s t A : ℕ} {e : ℝ} (hR : 0 < A) (hF : ∀ a, Fintype.card (Ch (R a)) ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (M : Finset ℕ) (Ω₀ : Finset Ω) (T : Finset ℕ)
    (selected : Ω → Finset ℕ) (p : ℕ → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hw : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hscarce : (Fintype.card (Ch d × Ch P) * A ^ s) *
      (Finset.univ.filter fun ψ : Ch W =>
        (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ (h * s)) :
    ∃ ω ∈ Ω₀, ∃ X : Finset ℕ, X.card < h*s ∧ (X ∩ selected ω).card ≤ k ∧
      ((T.filter (tags F b u v r α t e X D l (selected ω))).card : ℝ) < q₀ := by
  have hi : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim (α := DecidableEq ℕ) _ _
  rw [← hi]
  unfold tags
  refine exists_shortage (G := (ZMod W)ˣ) (ι := ↥F) (α := Word W d P R)
    (F := fun a => Ch (R a)) (H := Ch d × Ch P) (K := fun p => Ch p)
    (fun j => b j) Word.high Word.full Word.tag (valid F b u v r α t e)
    Word.main (fun _ => 1) (fun j => readPair u v j)
    (fun j a => readLast (r a j)) Word.common Word.extra (fun p => restrictChar (α p))
    hR hF hB hD hbin (fun _ hx => hx.1) (fun _ hx => hx.2.1)
    (fun _ _ => norm_one) ?_ ?_ hsmall M Ω₀ T selected p w hρ hρ1 hq hp hw
    hLower hNeed hscarce
  · intro x _ j
    change ‖x.common.1 (Additive.ofMul (u j)) * x.common.2 (Additive.ofMul (v j)) *
      x.extra (Additive.ofMul (r x.tag j))‖ = 1
    rw [norm_mul, norm_mul, x.common.1.norm_apply, x.common.2.norm_apply, x.extra.norm_apply,
      one_mul, one_mul]
  · intro x hx
    simp only [one_mul]
    change (∑ j ∈ F.attach, ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖) ≤ e
    rw [Finset.sum_attach F (fun j => ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖)]
    exact hx.2.2

end BPSW.MasterRecord
#check @BPSW.MasterRecord.scarce_records
#print axioms BPSW.MasterRecord.scarce_records
