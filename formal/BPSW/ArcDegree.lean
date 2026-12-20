import BPSW.ArcGate
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.ArcDegree

private theorem card_affine (J : Finset ℕ) (c : ℤ) {a Y : ℕ}
    (hY : 0 < Y) (ha : Y ≤ a) :
    (J.filter (fun l : ℕ => |c-(a:ℤ)*(l:ℤ)| ≤ (Y:ℤ))).card ≤ 3 := by
  let S := J.filter (fun l : ℕ => |c-(a:ℤ)*(l:ℤ)| ≤ (Y:ℤ))
  change S.card ≤ 3
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm : m ∈ S := Finset.min'_mem S hn
    have hmGate := (Finset.mem_filter.mp hm).2
    rw [abs_le] at hmGate
    have hS : S ⊆ Finset.Icc m (m+2) := by
      intro l hl
      have hlGate := (Finset.mem_filter.mp hl).2
      rw [abs_le] at hlGate
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le S l hl, ?_⟩
      by_contra hle
      have hgap : (3:ℤ) ≤ (l:ℤ) - m := by omega
      have had : (a:ℤ)*((l:ℤ)-m) ≤ 2*(Y:ℤ) := calc
        _ = (c-(a:ℤ)*m) - (c-(a:ℤ)*l) := by ring
        _ ≤ (Y:ℤ) - (-(Y:ℤ)) := sub_le_sub hmGate.2 hlGate.1
        _ = _ := by ring
      have hmul := mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg a)
      have ha' : (Y:ℤ) ≤ a := Int.ofNat_le.mpr ha
      have hY' : (0:ℤ) < Y := by exact_mod_cast hY
      linarith only [hmul.trans had, ha', hY']
    refine (Finset.card_le_card hS).trans ?_
    rw [Nat.card_Icc]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    decide

theorem card_right (J : Finset ℕ) (M : ℕ) {a b Y : ℕ} (hY : 0 < Y) (ha : Y ≤ a) :
    (J.filter (fun l => |ArcGate.t a b M (1+l)| ≤ (Y:ℤ))).card ≤ 3 := by
  have he (l : ℕ) : ArcGate.t a b M (1+l) = ((b:ℤ)*M-a) - (a:ℤ)*l := by
    unfold ArcGate.t
    push_cast
    ring
  simpa only [he] using card_affine J ((b:ℤ)*M-a) hY ha

theorem card_left (J : Finset ℕ) (M : ℕ) {a b Y : ℕ} (hY : 0 < Y) (hb : Y ≤ b) :
    (J.filter (fun l => |ArcGate.t a b (1+l) M| ≤ (Y:ℤ))).card ≤ 3 := by
  have he (l : ℕ) : ArcGate.t a b (1+l) M = -ArcGate.t b a M (1+l) := by
    unfold ArcGate.t
    ring
  simpa only [he, abs_neg] using card_right J M (a := b) (b := a) hY hb

private theorem sum_const_if {J : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] {x : ℝ}
    (hx : 0 ≤ x) (hcard : (J.filter P).card ≤ 3) :
    (∑ l ∈ J, if P l then x else 0) ≤ 3*x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hx

theorem sum_right (J : Finset ℕ) (M : ℕ) (f : ℕ → ℝ) {a b Y : ℕ}
    (hY : 0 < Y) (ha : Y ≤ a) (hf : 0 ≤ f M) :
    (∑ l ∈ J, if |ArcGate.t a b M (1+l)| ≤ (Y:ℤ) then f M else 0) ≤ 3*f M :=
  sum_const_if hf (card_right J M hY ha)

theorem sum_left (J : Finset ℕ) (M : ℕ) (f : ℕ → ℝ) {a b Y : ℕ}
    (hY : 0 < Y) (hb : Y ≤ b) (hf : 0 ≤ f M) :
    (∑ l ∈ J, if |ArcGate.t a b (1+l) M| ≤ (Y:ℤ) then f M else 0) ≤ 3*f M :=
  sum_const_if hf (card_left J M hY hb)

end BPSW.ArcDegree

#check @BPSW.ArcDegree.card_right
#check @BPSW.ArcDegree.card_left
#check @BPSW.ArcDegree.sum_right
#check @BPSW.ArcDegree.sum_left
#print axioms BPSW.ArcDegree.card_right
#print axioms BPSW.ArcDegree.card_left
#print axioms BPSW.ArcDegree.sum_right
#print axioms BPSW.ArcDegree.sum_left
