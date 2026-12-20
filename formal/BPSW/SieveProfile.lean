import BPSW.SieveDerivative
import BPSW.SievePhi

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SievePhi BPSW.SievePeak BPSW.SieveDerivative BPSW.SieveZero

namespace BPSW.SieveProfile

variable {q : ℕ} [NeZero q] {u H : ℝ} {m : ℕ}

noncomputable def shape (u : ℝ) (m n : ℕ) := phi (Real.log n / u)^m

noncomputable def scale (u : ℝ) (m : ℕ) := (Real.exp 1 / u)^m

theorem form (u : ℝ) (m n : ℕ) :
    shape u m n = scale u m * kernel (m / u) m n := by
  unfold shape scale phi kernel
  rw [Real.exp_sub,mul_pow,div_pow,div_pow,div_pow,← Real.exp_nat_mul (Real.log n / u),
    show (m:ℝ) * (Real.log n / u) = (m / u) * Real.log n by ring]
  ring

theorem good (hu : 0 < u) (m n : ℕ) : 0 ≤ shape u m n ∧ shape u m n ≤ 1 := by
  have hn : 0 ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  obtain ⟨hl,hh⟩ := SievePhi.bound (div_nonneg hn hu.le)
  exact ⟨pow_nonneg hl _,pow_le_one₀ hl hh⟩

theorem peak (hu : 0 < u) (hm : 0 < m) (a b : ℕ) :
    SieveInterval.Peak a b (shape u m) := by
  intro i j k hi hij hjk hk
  simp only [form]
  have hs : 0 ≤ scale u m := by unfold scale; positivity
  rw [← mul_min_of_nonneg _ _ hs]
  exact mul_le_mul_of_nonneg_left (SievePeak.peak (by positivity : 0 < (m:ℝ)/u)
    m a b i j k hi hij hjk hk) hs

theorem full (χ : DirichletCharacter ℂ q) (hu : 0 < u) (hm : 0 < m) :
    ∃ z : ℂ, HasSum (atom χ (shape u m)) z ∧
      ‖z‖ = scale u m * ‖iteratedDeriv m (logDeriv (DirichletCharacter.LFunction χ))
        (center (m/u))‖ := by
  rw [show shape u m = fun n => scale u m * kernel (m / u) m n from funext (form u m)]
  exact scaled χ (by positivity) _ _ (by unfold scale; positivity)

noncomputable def decay (u H : ℝ) (m : ℕ) := Real.exp (-(m:ℝ) * (H/(2*u+H))^2)

theorem tail (hu : 0 < u) (hH : 0 < H) (m : ℕ) {n : ℕ} (hn : 0 < n)
    (hout : Real.log n ≤ u-H ∨ u+H ≤ Real.log n) :
    shape u (m+1) n ≤ ((Real.exp 1 / u) * kernel (1/u) 1 n) * decay u H m := by
  refine (SievePhi.tail hu hH (Real.log_nonneg (by exact_mod_cast hn :
    (1:ℝ) ≤ n)) hout m).trans_eq ?_
  have h := form u 1 n
  simp only [shape,scale,pow_one,Nat.cast_one] at h
  rw [h]
  rfl

end BPSW.SieveProfile

#check @BPSW.SieveProfile.form
#check @BPSW.SieveProfile.good
#check @BPSW.SieveProfile.peak
#check @BPSW.SieveProfile.full
#check @BPSW.SieveProfile.tail
#print axioms BPSW.SieveProfile.form
#print axioms BPSW.SieveProfile.good
#print axioms BPSW.SieveProfile.peak
#print axioms BPSW.SieveProfile.full
#print axioms BPSW.SieveProfile.tail
