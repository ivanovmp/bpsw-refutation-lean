import BPSW.SlotRows
import BPSW.MassConvolution

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.SlotWeight

noncomputable def axis (p R : ℕ) (x : ℝ) :=
  MassRamp.cut p R x / max ((↑(4*p+1:ℕ):ℝ)/R) x

noncomputable def g (p R j m : ℕ) (l : List ℕ) :=
  (l.map (fun (q : ℕ) => axis p R (Real.log q / Real.log m))).prod /
    ((j.factorial:ℝ)*(↑((j-1).factorial):ℝ))

private theorem axis_mul {p R : ℕ} (hR : 0 < R) (x : ℝ) :
    x * axis p R x = MassRamp.cut p R x := by
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  by_cases h : x ≤ (↑(4*p+1:ℕ):ℝ)/R
  · have hsmall := (le_div_iff₀ hR').mp h
    have hc : MassRamp.cut p R x = 0 := by
      unfold MassRamp.cut
      rw [max_eq_left (by linarith only [hsmall]), min_eq_right zero_le_one]
    simp [axis, hc]
  · have hlarge := lt_of_not_ge h
    have hx : 0 < x := (div_pos (by positivity) hR').trans hlarge
    rw [axis, max_eq_right hlarge.le]
    field_simp [hx.ne']

private theorem factor {p R m w q : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0) (hq : q.Prime) :
    MassConvolution.P w q * axis p R (Real.log q / Real.log m) =
      Real.log m * MassRamp.ramp p R m q := by
  by_cases h : w < q
  · rw [MassConvolution.P, if_pos ⟨hq, h⟩]
    have hlog : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
    have hqlog : Real.log q = Real.log m * (Real.log q / Real.log m) := by
      field_simp [hlog]
    calc
      _ = (Real.log m * (Real.log q / Real.log m)) *
          axis p R (Real.log q / Real.log m) := congrArg (· * _) hqlog
      _ = _ := by rw [mul_assoc, axis_mul hR]; rfl
  · simp [MassConvolution.P, hq, h, hw q hq.one_le (le_of_not_gt h)]

private theorem list_product {p R m w : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0)
    {l : List ℕ} (hp : ∀ q ∈ l, q.Prime) :
    (l.map (MassConvolution.P w)).prod *
      (l.map (fun (q : ℕ) => axis p R (Real.log q / Real.log m))).prod =
        (Real.log m)^l.length * (l.map (MassRamp.ramp p R m)).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq := factor hm hR hw (hp q List.mem_cons_self)
    have hl := ih fun a ha => hp a (List.mem_cons_of_mem q ha)
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      _ = (MassConvolution.P w q * axis p R (Real.log q / Real.log m)) *
          ((l.map (MassConvolution.P w)).prod *
            (l.map (fun (a : ℕ) => axis p R (Real.log a / Real.log m))).prod) := by ring
      _ = _ := by rw [hq, hl]; ring

private theorem eq_piece {p R m w j : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0)
    {l : List ℕ} (hlen : l.length = j) (hp : ∀ q ∈ l, q.Prime) :
    (l.map (MassConvolution.P w)).prod * g p R j m l *
        ((↑((j-1).factorial):ℝ)/(Real.log m)^j) = MassFilter.piece p R m l := by
  have hlog : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj' : ((j-1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j-1))
  have hl := list_product hm hR hw hp
  rw [hlen] at hl
  rw [g, ← mul_div_assoc ((l.map (MassConvolution.P w)).prod), hl, MassFilter.piece, hlen]
  field_simp [hlog, hj, hj']

theorem sum_eq {p R m w : ℕ} (hm : 1 < m) (hR : 0 < R)
    (hw : ∀ q : ℕ, 1 ≤ q → q ≤ w → MassRamp.ramp p R m q = 0) (j : ℕ) :
    (∑ l ∈ SlotRows.rows m j, (l.map (MassConvolution.P w)).prod * g p R j m l *
      ((↑((j-1).factorial):ℝ)/(Real.log m)^j)) =
      ∑ l ∈ (MassFilter.orders m).filter (fun l => l.length = j), MassFilter.piece p R m l := by
  let f (l : List ℕ) := (l.map (MassConvolution.P w)).prod * g p R j m l *
    ((↑((j-1).factorial):ℝ)/(Real.log m)^j)
  change (∑ l ∈ SlotRows.rows m j, f l) = _
  have hm' : 0 < m := (by decide : 0 < 1).trans hm
  let S := (SlotRows.rows m j).filter (fun l => ∀ q ∈ l, q.Prime)
  calc
    _ = ∑ l ∈ S, f l := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hn
      have hh : ¬ ∀ q ∈ l, q.Prime := fun hp => hn (Finset.mem_filter.mpr ⟨hl, hp⟩)
      push Not at hh
      obtain ⟨q, hq, hp⟩ := hh
      have hzero : (l.map (MassConvolution.P w)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, by simp [MassConvolution.P, hp]⟩)
      simp [f, hzero]
    _ = ∑ l ∈ S, MassFilter.piece p R m l := by
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨hrow, hprime⟩ := Finset.mem_filter.mp hl
      exact eq_piece hm hR hw ((SlotRows.mem hm').mp hrow).1 hprime
    _ = _ := by
      dsimp only [S]
      rw [SlotRows.prime_rows hm']

end BPSW.SlotWeight

#check @BPSW.SlotWeight.sum_eq
#print axioms BPSW.SlotWeight.sum_eq
