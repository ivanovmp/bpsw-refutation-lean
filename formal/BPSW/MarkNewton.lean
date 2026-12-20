import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.MarkNewton

def c : List ℤ → ℕ → ℤ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::l, d+1 => c l (d+1) - a*c l d

theorem zero (l : List ℤ) : c l 0 = 1 := by cases l <;> rfl

theorem above_length {l : List ℤ} {d : ℕ} (h : l.length < d) : c l d = 0 := by
  induction l generalizing d with
  | nil =>
    cases d with
    | zero => simp at h
    | succ d => rfl
  | cons a l ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      simp only [List.length_cons] at h
      rw [c, ih (by omega : l.length < d+1), ih (by omega : l.length < d), mul_zero, sub_zero]

def coeff {k : ℕ} (y : Fin k → ℤ) (d : ℕ) : ℤ := c (List.ofFn y) d

def power {k : ℕ} (y : Fin k → ℤ) (d : ℕ) : ℤ := ∑ i, y i ^ d

private def listPower (l : List ℤ) (d : ℕ) : ℤ := (l.map (fun a => a^d)).sum

private theorem listPower_cons (a : ℤ) (l : List ℤ) (d : ℕ) :
    listPower (a::l) d = a^d + listPower l d := rfl

private theorem listPower_ofFn {k : ℕ} (y : Fin k → ℤ) (d : ℕ) :
    listPower (List.ofFn y) d = power y d := by
  simp only [listPower, List.map_ofFn, List.sum_ofFn, Function.comp_def, power]

private def convolution (l : List ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d+1), listPower l (j+1)*c l (d-j)

private theorem row_cons (a : ℤ) (l : List ℤ) (f : ℕ → ℤ) (d : ℕ) :
    (∑ j ∈ Finset.range (d+2), f j*c (a::l) (d+1-j)) =
    (∑ j ∈ Finset.range (d+2), f j*c l (d+1-j)) -
      a*(∑ j ∈ Finset.range (d+1), f j*c l (d-j)) := by
  have he : (∑ j ∈ Finset.range (d+1), f j*c (a::l) (d+1-j)) =
      (∑ j ∈ Finset.range (d+1), f j*c l (d+1-j)) -
        a*(∑ j ∈ Finset.range (d+1), f j*c l (d-j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp only [show d+1-j = (d-j)+1 by omega, c]
    ring
  simp only [Finset.sum_range_succ (fun j => f j*c (a::l) (d+1-j)) (d+1),
    Finset.sum_range_succ (fun j => f j*c l (d+1-j)) (d+1), Nat.sub_self, zero, mul_one, he]
  ring

private theorem geometric (a : ℤ) (l : List ℤ) (d : ℕ) :
    (∑ j ∈ Finset.range (d+2), a^(j+1)*c l (d+1-j)) =
      a*(∑ j ∈ Finset.range (d+1), a^(j+1)*c l (d-j)) + a*c l (d+1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.zero_add, pow_one, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show d+1-(j+1) = d-j by omega, pow_succ]
  ring

private theorem convolution_cons (a : ℤ) (l : List ℤ) (d : ℕ) :
    convolution (a::l) (d+1) = convolution l (d+1) - a*convolution l d + a*c l (d+1) := by
  unfold convolution
  rw [row_cons a l (fun j => listPower (a::l) (j+1)) d]
  simp only [listPower_cons, add_mul, Finset.sum_add_distrib]
  rw [geometric]
  ring

private theorem newton_list (l : List ℤ) (d : ℕ) :
    (↑(d+1 : ℕ) : ℤ)*c l (d+1) + convolution l d = 0 := by
  induction l generalizing d with
  | nil => simp [c, convolution, listPower]
  | cons a l ih =>
    cases d with
    | zero =>
      have h := ih 0
      simp only [convolution, Finset.sum_range_one, Nat.zero_add, Nat.sub_zero, Nat.cast_one,
        c, zero, one_mul, mul_one, listPower_cons, pow_one] at h ⊢
      calc
        _ = c l 1 + listPower l 1 := by ring
        _ = _ := h
    | succ d =>
      rw [convolution_cons]
      calc
        _ = ((↑((d+1)+1 : ℕ) : ℤ)*c l ((d+1)+1) + convolution l (d+1)) -
            a*((↑(d+1 : ℕ) : ℤ)*c l (d+1) + convolution l d) := by
          simp only [c, Nat.cast_add, Nat.cast_one]
          ring
        _ = _ := by rw [ih (d+1), ih d, mul_zero, sub_zero]

theorem newton {k : ℕ} (y : Fin k → ℤ) (d : ℕ) :
    (↑(d+1 : ℕ) : ℤ)*coeff y (d+1) +
      (∑ j ∈ Finset.range d, power y (j+1)*coeff y (d-j)) + power y (d+1) = 0 := by
  have h := newton_list (List.ofFn y) d
  unfold convolution at h
  rw [Finset.sum_range_succ] at h
  simpa only [Nat.sub_self, zero, mul_one, listPower_ofFn, coeff, add_assoc] using h

private theorem eval_list (l : List ℤ) (z : ℤ) :
    (l.map (fun a => z-a)).prod =
      ∑ d ∈ Finset.range (l.length+1), c l d*z^(l.length-d) := by
  induction l with
  | nil => simp [c]
  | cons a l ih =>
    let n := l.length
    change (z-a)*(l.map (fun b => z-b)).prod =
      ∑ d ∈ Finset.range (n+2), c (a::l) d*z^(n+1-d)
    rw [ih]
    have hsplit : (∑ d ∈ Finset.range (n+2), c (a::l) d*z^(n+1-d)) =
        (∑ j ∈ Finset.range (n+1), (c l (j+1)-a*c l j)*z^(n-j)) + z^(n+1) := by
      rw [Finset.sum_range_succ']
      simp only [c, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, one_mul]
    have hmain : (∑ j ∈ Finset.range (n+1), c l (j+1)*z^(n-j)) + z^(n+1) =
        z*(∑ j ∈ Finset.range (n+1), c l j*z^(n-j)) := calc
      _ = ∑ j ∈ Finset.range (n+2), c l j*z^(n+1-j) := by
        rw [Finset.sum_range_succ' (fun j => c l j*z^(n+1-j)) (n+1)]
        simp only [zero, Nat.sub_zero, one_mul, Nat.succ_sub_succ_eq_sub]
      _ = ∑ j ∈ Finset.range (n+1), c l j*z^(n+1-j) := by
        rw [Finset.sum_range_succ, above_length (show l.length < n+1 from Nat.lt_succ_self _),
          zero_mul, add_zero]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [show n+1-j = (n-j)+1 by omega, pow_succ]
        ring
    rw [hsplit]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum]
    change z*(∑ j ∈ Finset.range (n+1), c l j*z^(n-j)) -
      a*(∑ j ∈ Finset.range (n+1), c l j*z^(n-j)) = _
    rw [← hmain]
    ring

theorem eval {k : ℕ} (y : Fin k → ℤ) (z : ℤ) :
    (∏ i, (z-y i)) = ∑ d ∈ Finset.range (k+1), coeff y d*z^(k-d) := by
  simpa only [List.map_ofFn, List.prod_ofFn, List.length_ofFn, Function.comp_def, coeff]
    using eval_list (List.ofFn y) z

end BPSW.MarkNewton

#check @BPSW.MarkNewton.zero
#check @BPSW.MarkNewton.above_length
#check @BPSW.MarkNewton.newton
#check @BPSW.MarkNewton.eval
#print axioms BPSW.MarkNewton.zero
#print axioms BPSW.MarkNewton.above_length
#print axioms BPSW.MarkNewton.newton
#print axioms BPSW.MarkNewton.eval
