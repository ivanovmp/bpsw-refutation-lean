import BPSW.GramDiagonal
import BPSW.GramRaw
import BPSW.GramEnds

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical ComplexConjugate

namespace BPSW.GramCoprime

open MinorCase (Data)
open MinorMidpoint (Point Choice grid res)
open MinorArray (total)
open GramTagLift (Index raw)
open GramDiagonal (Bound)
open GramEnds (Draw Allowed seen)

noncomputable def kernel (d : Data) (Δ : ℕ) (x y : Index) : ℂ :=
  if y.2.Coprime x.2 then raw d Δ x y else 0

/-- Restrict both sides of a form by extending the two vectors by zero. -/
theorem restrict {α : Type} {S T : Finset α} {A : α → α → ℂ} {R : ℝ}
    (hST : S ⊆ T) (h : Bound T A R) : Bound S A R := by
  intro u v
  let extend (f : α → ℂ) (x : α) := if x ∈ S then f x else 0
  have henergy (f : α → ℂ) :
      (∑ x ∈ T, ‖extend f x‖^2) = ∑ x ∈ S, ‖f x‖^2 := calc
    _ = ∑ x ∈ S, ‖extend f x‖^2 :=
      (Finset.sum_subset hST (fun x _ hx => by simp [extend, hx])).symm
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [extend, if_pos hx]
  have hform : (∑ x ∈ T, ∑ y ∈ T, conj (extend u x)*A x y*extend v y) =
      ∑ x ∈ S, ∑ y ∈ S, conj (u x)*A x y*v y := calc
    _ = ∑ x ∈ S, ∑ y ∈ T, conj (extend u x)*A x y*extend v y :=
      (Finset.sum_subset hST (fun x _ hx => by simp [extend, hx])).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [show extend u x = u x from if_pos hx]
      calc
        _ = ∑ y ∈ S, conj (u x)*A x y*extend v y :=
          (Finset.sum_subset hST (fun y _ hy => by simp [extend, hy])).symm
        _ = _ := Finset.sum_congr rfl fun y hy => by simp only [extend, if_pos hy]
  have hh := h (extend u) (extend v)
  rw [hform, henergy, henergy] at hh
  exact hh

theorem bound {d : Data} {t : Point} {r : Draw d}
    (ht : t ∈ grid (res d)) (hr : Allowed d r) (w : Choice d) :
    Bound (seen d t r w) (kernel d (total r.2)) (4^8000*GramPhysical.rate d) := by
  let S := seen d t r w
  let E := S.image Prod.fst
  let T := PairTags.tags d.I d.P d.y
  have htag {x : Index} (hx : x ∈ S) : x.2 ∈ T :=
    (GramEnds.mem.mp (GramEnds.holds.mp hx).1).1.2
  have hsub : S ⊆ E ×ˢ T := fun x hx =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, htag hx⟩
  have hT : ∀ c ∈ T, c < ArcTask.modulus d.b := fun c hc =>
    (PairTags.bounds d.hf d.hg _ c hc).2.2.1.trans (MinorKernel.modulus d.box)
  have hraw : Bound (E ×ˢ T) (raw d (total r.2)) (GramPhysical.rate d) :=
    GramRaw.bound ht (GramEnds.valid hr t w) T hT
  have hR : 0 ≤ GramPhysical.rate d := by unfold GramPhysical.rate; positivity
  let label (i : ℕ) (x : Index) := TagChoice.extend (d.r x.2) i
  have hmask := GramDiagonal.remove hR (restrict hsub hraw) d.I label
  rw [d.hf.card] at hmask
  have hiff (x y : Index) (hx : x ∈ S) (hy : y ∈ S) :
      (∀ i ∈ d.I, label i x ≠ label i y) ↔ y.2.Coprime x.2 := by
    have hcop : (TagChoice.product (d.r x.2)).Coprime (TagChoice.product (d.r y.2)) ↔
        y.2.Coprime x.2 := by
      rw [d.sec _ (htag hx), d.sec _ (htag hy), Nat.coprime_comm]
    have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
    rw [← hcop, MinorTag.coprime_iff d.hf hg]
    constructor
    · intro h i he
      exact (h i.val i.property) (by
        simpa only [label, TagChoice.extend, dif_pos i.property] using congrArg Subtype.val he)
    · intro h i hi he
      apply h ⟨i,hi⟩
      apply Subtype.ext
      simpa only [label, TagChoice.extend, dif_pos hi] using he
  intro u v
  have heq : (∑ x ∈ S, ∑ y ∈ S, conj (u x)*kernel d (total r.2) x y*v y) =
      ∑ x ∈ S, ∑ y ∈ S,
        conj (u x)*(if ∀ i ∈ d.I, label i x ≠ label i y then raw d (total r.2) x y else 0)*v y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases hc : y.2.Coprime x.2
    · simp only [kernel, if_pos hc, if_pos ((hiff x y hx hy).mpr hc)]
    · have hn : ¬ ∀ i ∈ d.I, label i x ≠ label i y := fun hh => hc ((hiff x y hx hy).mp hh)
      simp only [kernel, if_neg hc, if_neg hn]
  change ‖∑ x ∈ S, ∑ y ∈ S, conj (u x)*kernel d (total r.2) x y*v y‖^2 ≤ _
  rw [heq]
  exact hmask u v

end BPSW.GramCoprime

#check @BPSW.GramCoprime.kernel
#print axioms BPSW.GramCoprime.kernel
#check @BPSW.GramCoprime.restrict
#print axioms BPSW.GramCoprime.restrict
#check @BPSW.GramCoprime.bound
#print axioms BPSW.GramCoprime.bound
