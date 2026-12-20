import BPSW.TerminalAxis
import BPSW.TerminalDifference
import BPSW.TerminalVanish
import Mathlib.Data.List.Forall2

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.TerminalProductLip

noncomputable def C (R : ℕ) : ℝ := (R:ℝ)*((R:ℝ)+1)^R*(4*(R:ℝ)^2)

theorem C_nonneg (R : ℕ) : 0 ≤ C R := by
  unfold C
  positivity

private theorem product_bound (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (l : List ℕ) : |(l.map f).prod| ≤ B^l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hf q) ih (abs_nonneg _) hB

private theorem product_lip (f g : ℕ → ℝ) {B E : ℝ} (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ q, |f q| ≤ B) (hg : ∀ q, |g q| ≤ B)
    {l a : List ℕ} (hrel : l.Forall₂ (fun x y => |f x-g y| ≤ E) a) :
    |(l.map f).prod - (a.map g).prod| ≤ (l.length:ℝ)*B^l.length*E := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction hrel with
  | nil => simp
  | @cons x y l a hxy htail ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, pow_succ]
    have he : f x * (l.map f).prod - g y * (a.map g).prod =
        f x * ((l.map f).prod - (a.map g).prod) + (f x-g y) * (a.map g).prod := by ring
    rw [he]
    calc
      _ ≤ |f x * ((l.map f).prod - (a.map g).prod)| + |(f x-g y) * (a.map g).prod| :=
        abs_add_le _ _
      _ = |f x| * |(l.map f).prod - (a.map g).prod| + |f x-g y| * |(a.map g).prod| := by
        rw [abs_mul, abs_mul]
      _ ≤ B * ((l.length:ℝ)*B^l.length*E) + E*B^a.length :=
        add_le_add (mul_le_mul (hf x) ih (abs_nonneg _) hB0)
          (mul_le_mul hxy (product_bound g hB0 hg a) (abs_nonneg _) hE)
      _ ≤ _ := by
        have hlen := htail.length_eq
        rw [← hlen]
        have hExtra : E*B^l.length ≤ E*B^l.length*B :=
          le_mul_of_one_le_right (mul_nonneg hE (pow_nonneg hB0 _)) hB
        linarith only [hExtra]

theorem lip {p R m t j : ℕ} {l a : List ℕ} (hR : 0 < R) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) :
    |SlotValue.tests p R m j l - SlotValue.tests p R t j a| ≤ C R * TerminalPrefix.D m t j l a := by
  have hD : 0 ≤ TerminalPrefix.D m t j l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hj : R ≤ j
  · rw [TerminalVanish.vanish hj hm hR hl, TerminalVanish.vanish hj ht hR ha, sub_self, abs_zero]
    exact mul_nonneg (C_nonneg R) hD
  have hjR : j ≤ R := (lt_of_not_ge hj).le
  let f (q : ℕ) := SlotWeight.axis p R (Real.log q / Real.log m)
  let g (q : ℕ) := SlotWeight.axis p R (Real.log q / Real.log t)
  let B : ℝ := (R:ℝ)+1
  let E : ℝ := 4*(R:ℝ)^2*TerminalPrefix.D m t j l a
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : 1 ≤ B := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have hf (q : ℕ) : |f q| ≤ B := by
    obtain ⟨h0, h1⟩ := TerminalAxis.bound p hR (Real.log q / Real.log m)
    rw [show f q = SlotWeight.axis p R (Real.log q / Real.log m) from rfl, abs_of_nonneg h0]
    exact h1.trans (le_add_of_nonneg_right zero_le_one)
  have hg (q : ℕ) : |g q| ≤ B := by
    obtain ⟨h0, h1⟩ := TerminalAxis.bound p hR (Real.log q / Real.log t)
    rw [show g q = SlotWeight.axis p R (Real.log q / Real.log t) from rfl, abs_of_nonneg h0]
    exact h1.trans (le_add_of_nonneg_right zero_le_one)
  have hll := ((SlotRows.mem (by omega : 0 < m)).mp hl).1
  have haal := ((SlotRows.mem (by omega : 0 < t)).mp ha).1
  have hrel : l.Forall₂ (fun x y => |f x-g y| ≤ E) a := by
    refine List.forall₂_of_length_eq_of_get (hll.trans haal.symm) fun i hi hi' => ?_
    have h1 : SlotIndex.entry i l = l.get ⟨i, hi⟩ := by
      simp only [SlotIndex.entry, List.getElem?_eq_getElem hi, Option.getD_some, List.get_eq_getElem]
    have h2 : SlotIndex.entry i a = a.get ⟨i, hi'⟩ := by
      simp only [SlotIndex.entry, List.getElem?_eq_getElem hi', Option.getD_some, List.get_eq_getElem]
    rw [← h1, ← h2]
    calc
      _ ≤ (2*(R:ℝ)^2) * |TerminalTheta.θ i m l - TerminalTheta.θ i t a| :=
        TerminalAxis.lip p hR _ _
      _ ≤ (2*(R:ℝ)^2)*(2*TerminalPrefix.D m t j l a) :=
        mul_le_mul_of_nonneg_left (TerminalDifference.bound hm ht hl ha (by omega)) (by positivity)
      _ = _ := by unfold E; ring
  have hprod := product_lip f g hB hE hf hg hrel
  rw [hll] at hprod
  have hconst : (j:ℝ)*B^j*E ≤ C R * TerminalPrefix.D m t j l a := calc
    _ ≤ (R:ℝ)*B^R*E := mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hjR) (pow_le_pow_right₀ hB hjR)
        (pow_nonneg (zero_le_one.trans hB) _) (Nat.cast_nonneg _)) hE
    _ = _ := by unfold B E C; ring
  let d : ℝ := (j.factorial:ℝ)*((j-1).factorial:ℝ)
  have hFactorial (k : ℕ) : (1:ℝ) ≤ k.factorial := by exact_mod_cast (Nat.factorial_pos k)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le (hFactorial j) (hFactorial (j-1))
  change |(l.map f).prod/d - (a.map g).prod/d| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (zero_le_one.trans hd)]
  exact (div_le_self (abs_nonneg _) hd).trans (hprod.trans hconst)

end BPSW.TerminalProductLip

#check @BPSW.TerminalProductLip.C_nonneg
#check @BPSW.TerminalProductLip.lip
#print axioms BPSW.TerminalProductLip.C_nonneg
#print axioms BPSW.TerminalProductLip.lip
