import BPSW.SieveHigh
import BPSW.SieveWindowNorm

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SieveAverage BPSW.SievePrimitive BPSW.SieveHigh
open BPSW.MasterCrt

namespace BPSW.SieveWindow

noncomputable def bad (T : Finset ℕ) (w : ℕ → ℝ) (D F N : ℕ) (e : ℝ) :=
  (Finset.Ioc F N).filter fun n => feasible D n ∧
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖

variable {T S : Finset ℕ} {w : ℕ → ℝ} {D F N x Y Q R : ℕ} {L e : ℝ}

theorem feasible_bad {n : ℕ} (h : n ∈ bad T w D F N e) : feasible D n :=
  (Finset.mem_filter.mp h).2.1

noncomputable def cap (D Z Y x j R : ℕ) (L e : ℝ) :=
  ((L^2 / (Y:ℝ))^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2) *
    (((D:ℝ)/R)^(1/8:ℝ) * Z)

theorem slice (hp : Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hY : 0 < Y) (hw : ∀ a ∈ T, w a ≠ 0 → Y < a ∧ |w a| ≤ L/(a:ℝ))
    (he : 0 < e) (j Z : ℕ) (hj : Q^3 ≤ x^j)
    (hb : S ⊆ bad T w D F N e) (hr : 0 < R)
    (hs : ∀ n ∈ S, R ≤ n ∧ n ≤ Q) :
    budget D S id (fun _ => (Z : ℝ)) ≤ cap D Z Y x j R L e := by
  have hh := band hp hx hX (S := S)
    (fun n hn => ⟨(feasible_bad (hb hn)).1,(hs n hn).2⟩) he
    (w := w) (fun _ hn => (Finset.mem_filter.mp (hb hn)).2.2) j hj
  have hn := SieveWindowNorm.bound T w Y hY L hw
  have hc : (S.card:ℝ) ≤ (L^2 / (Y:ℝ))^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2 := by
    refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => sq_nonneg _) hn j)
        (by positivity)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ ((D:ℝ)/R)^(1/8:ℝ) * Z))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun n hn' => ?_
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    (Nat.cast_nonneg Z)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hr)
    (Nat.cast_le.mpr (hs n hn').1)

end BPSW.SieveWindow

#check @BPSW.SieveWindow.feasible_bad
#check @BPSW.SieveWindow.slice
#print axioms BPSW.SieveWindow.feasible_bad
#print axioms BPSW.SieveWindow.slice
