import BPSW.MarkNewton
import BPSW.MarkCancel
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MarkShift


open BPSW.MarkNewton
variable {k b s : ℕ}

theorem translate (x : Fin b → ℤ) (A : ℤ) (d : ℕ) :
    power (fun i => x i - A) d =
    ∑ j ∈ Finset.range (d+1), power x j * (-A)^(d-j) * (d.choose j : ℤ) := by
  simp only [power,sub_eq_add_neg,add_pow,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem trans_eq (x y : Fin k → ℤ) (u v u' v' : Fin s → ℤ)
    (he : ∀ j, 1 ≤ j → j ≤ k →
      (power u j - power v j) - power x j = (power u' j - power v' j) - power y j)
    (A : ℤ) {d : ℕ} (hd : d ≤ k) :
    (power (fun i => u i-A) d - power (fun i => v i-A) d) - power (fun i => x i-A) d =
    (power (fun i => u' i-A) d - power (fun i => v' i-A) d) - power (fun i => y i-A) d := by
  simp only [translate,← Finset.sum_sub_distrib,← sub_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · simp [hj0,power]
  rw [he j (by omega) (by omega)]

def affine (a l : ℤ) (x : Fin b → ℤ) := fun i => a+l*x i

private theorem scale (x : Fin b → ℤ) (A l : ℤ) (d : ℕ) :
    power (fun i => affine A l x i-A) d = l^d * power x d := by
  simp only [affine,power,add_sub_cancel_left,mul_pow,Finset.mul_sum]

private theorem center (x : Fin b → ℤ) (a l c : ℤ) (d : ℕ) :
    power (fun i => affine a l x i-(a+l*c)) d =
    l^d * power (fun i => x i-c) d := by
  simp only [affine,power,add_sub_add_left_eq_sub,← mul_sub,mul_pow,Finset.mul_sum]

theorem match_power {a l c P : ℤ} (hl : l ≠ 0) (x y : Fin k → ℤ) (u v u' v' : Fin s → ℤ)
    (he : ∀ j, 1 ≤ j → j ≤ k →
      (power (affine (a+l*c) (l*P) u) j - power (affine (a+l*c) (l*P) v) j) -
        power (affine a l x) j =
      (power (affine (a+l*c) (l*P) u') j - power (affine (a+l*c) (l*P) v') j) -
        power (affine a l y) j)
    (d : ℕ) (hd : d ≤ k) :
    power (fun i => x i-c) d ≡ power (fun i => y i-c) d [ZMOD P^d] := by
  have hh := trans_eq _ _ _ _ _ _ he (a+l*c) hd
  rw [center,center,scale,scale,scale,scale,mul_pow] at hh
  apply Int.modEq_iff_dvd.mpr
  use (power u' d-power v' d)-(power u d-power v d)
  apply mul_left_cancel₀ (pow_ne_zero d hl)
  linear_combination hh

end BPSW.MarkShift

#check @BPSW.MarkShift.translate
#check @BPSW.MarkShift.match_power
#print axioms BPSW.MarkShift.translate
#print axioms BPSW.MarkShift.match_power
