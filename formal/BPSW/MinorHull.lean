import BPSW.MinorMeshCompare
import Mathlib.Data.Finset.Max

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorHull


def interval (P : ℝ → Prop) :=
  ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b

noncomputable def node (x y : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+y)/x

theorem bound {P : ℝ → Prop} (hi : interval P) {x y r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hl : ∀ a, P a → -1 ≤ x*a-y ∧ -1 ≤ r*a-t)
    (U V : Finset ℕ)
    (hu : ∀ i, i ∈ U ↔ P (node x y i))
    (hv : ∀ j, j ∈ V ↔ P (node r t j))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      4+2*(x/r) := by
  let S := U.image (node x y) ∪ V.image (node r t)
  have hu' {i} (h : i ∈ U) : node x y i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have hv' {j} (h : j ∈ V) : node r t j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have hP {a} (h : a ∈ S) : P a := by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi₀,rfl⟩ := Finset.mem_image.mp h
      exact (hu i).mp hi₀
    obtain ⟨i,hi₀,rfl⟩ := Finset.mem_image.mp h
    exact (hv i).mp hi₀
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha : P a := hP (S.min'_mem hs)
    have hb : P b := hP (S.max'_mem hs)
    refine MinorMeshCompare.bound U V x y r t hx hr
      ⟨a,b,(hl _ ha).1,(hl _ ha).2,?_,?_⟩ f m hm hf hp
    · exact fun i => ⟨fun h => ⟨S.min'_le _ (hu' h),S.le_max' _ (hu' h)⟩,
        fun h => (hu i).mpr (hi a _ b h.1 h.2 ha hb)⟩
    · exact fun j => ⟨fun h => ⟨S.min'_le _ (hv' h),S.le_max' _ (hv' h)⟩,
        fun h => (hv j).mpr (hi a _ b h.1 h.2 ha hb)⟩
  have eu : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨_,hu' h⟩
  have ev : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨_,hv' h⟩
  rw [eu,ev,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  positivity

end BPSW.MinorHull

#check @BPSW.MinorHull.bound
#print axioms BPSW.MinorHull.bound
