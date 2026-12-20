import BPSW.SlotSum

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.SlotLevel

noncomputable def cap (R n : ℕ) (e : ℝ) :=
  |e| + ∑ j ∈ Finset.range (n+1), (R:ℝ)^j

private theorem axis_bound {p R : ℕ} (hR : 0 < R) (x : ℝ) :
    0 ≤ SlotWeight.axis p R x ∧ SlotWeight.axis p R x ≤ R := by
  have hp : (1 : ℝ) ≤ (↑(4*p+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd : (↑(4*p+1:ℕ):ℝ)/R ≤ max ((↑(4*p+1:ℕ):ℝ)/R) x := le_max_left _ _
  have hpos := (div_pos (zero_lt_one.trans_le hp) hR').trans_le hd
  have hscale : (1 : ℝ) ≤ (R : ℝ) * max ((↑(4*p+1:ℕ):ℝ)/R) x := by
    simpa only [mul_comm] using hp.trans ((div_le_iff₀ hR').mp hd)
  have hcut : 0 ≤ MassRamp.cut p R x ∧ MassRamp.cut p R x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  exact ⟨div_nonneg hcut.1 hpos.le, (div_le_iff₀ hpos).mpr (hcut.2.trans hscale)⟩

private theorem product_bound {p R m : ℕ} (hR : 0 < R) (l : List ℕ) :
    let a := fun (q : ℕ) => SlotWeight.axis p R (Real.log q / Real.log m)
    0 ≤ (l.map a).prod ∧ (l.map a).prod ≤ (R:ℝ)^l.length := by
  dsimp only
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    obtain ⟨h0, h1⟩ := axis_bound (p := p) hR (Real.log q / Real.log m)
    exact ⟨mul_nonneg h0 ih.1, mul_le_mul h1 ih.2 ih.1 (Nat.cast_nonneg _)⟩

private theorem test_bound {p R m j : ℕ} (hR : 0 < R) {l : List ℕ} (hl : l.length = j) :
    |SlotValue.tests p R m j l| ≤ (R:ℝ)^j := by
  obtain ⟨h0, h1⟩ := product_bound (p := p) (m := m) hR l
  have hf (k : ℕ) : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast (Nat.factorial_pos k)
  have hd : (1 : ℝ) ≤ (j.factorial:ℝ)*(↑((j-1).factorial):ℝ) :=
    one_le_mul_of_one_le_of_one_le (hf j) (hf (j-1))
  rw [SlotValue.tests, SlotWeight.g, abs_of_nonneg (div_nonneg h0 (zero_le_one.trans hd))]
  exact (div_le_self h0 hd).trans (hl ▸ h1)

private theorem merge_length {i : ℕ} {l : List ℕ} (h : i+1 < l.length) :
    (SlotIndex.merge i l).length + 1 = l.length := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ => simp [SlotIndex.merge]
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons q l =>
      have hi : i+1 < l.length := by simp only [List.length_cons] at h; omega
      have hh := ih hi
      simp only [SlotIndex.merge, List.length_cons]
      omega

private theorem avg_bound {j : ℕ} {H : SlotReplace.Test} {l : List ℕ} {B : ℝ}
    (hj : 0 < j) (hl : l.length = j+1) (hH : ∀ l : List ℕ, l.length = j → |H l| ≤ B) :
    |SlotJoin.avg j H l| ≤ B := by
  rw [SlotJoin.avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hj)).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range j, |H (SlotIndex.merge i l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, B := by
      refine Finset.sum_le_sum fun i hi => hH _ ?_
      have hi' := Finset.mem_range.mp hi
      have hm := merge_length (l := l) (by omega : i+1 < l.length)
      omega
    _ = _ := by simp [mul_comm]

private theorem at_length {p R m : ℕ} (e : ℝ) (hR : 0 < R)
    (j : ℕ) (l : List ℕ) (hl : l.length = j) :
    |SlotTelescoping.level e (SlotValue.tests p R m) j l| ≤ cap R j e := by
  induction j generalizing l with
  | zero =>
    rw [SlotTelescoping.level, abs_zero, cap]
    positivity
  | succ j ih =>
    cases j with
    | zero =>
      rw [SlotTelescoping.level, abs_neg, cap]
      exact le_add_of_nonneg_right (by positivity)
    | succ j =>
      have ha := avg_bound (j := j+1) (l := l) (by omega) hl ih
      have hg := test_bound (p := p) (m := m) hR hl
      rw [SlotTelescoping.level]
      calc
        _ ≤ cap R (j+1) e + (R:ℝ)^(j+2) := (abs_add_le _ _).trans (add_le_add ha hg)
        _ = cap R (j+2) e := by
          unfold cap
          rw [Finset.sum_range_succ (f := fun i : ℕ => (R:ℝ)^i) (j+2), add_assoc]

theorem bound {p R m n j : ℕ} {l : List ℕ} (e : ℝ) (hR : 0 < R) (hj : j ≤ n)
    (hl : l.length = j) :
    |SlotTelescoping.level e (SlotValue.tests p R m) j l| ≤ cap R n e := by
  refine (at_length (p := p) (m := m) e hR j l hl).trans ?_
  unfold cap
  apply add_le_add (le_refl _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hj)) (fun _ _ _ => by positivity)

end BPSW.SlotLevel

#check @BPSW.SlotLevel.bound
#print axioms BPSW.SlotLevel.bound
