import BPSW.SieveProfile

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveDerivative BPSW.SievePeak BPSW.SieveProfile
open BPSW.SieveTwist BPSW.SieveZero

namespace BPSW.SieveTail

variable {q : ℕ} {u H : ℝ} {n : ℕ}

noncomputable def fee (u H : ℝ) (m : ℕ) :=
  4 * Real.exp 1 * u * decay u H m

private theorem compare (hu : 0 < u) (hn : 0 < n) :
    (Real.exp 1 / u * kernel (1/u) 1 n) * ((n:ℝ)⁻¹ * Λ n) ≤
      (4 * Real.exp 1 * u) * mass (1/(2*u)) n := by
  let d := 1/(2*u)
  have hd : 0 < d := by unfold d; positivity
  have he : kernel (1/u) 1 n * (n:ℝ)⁻¹ =
      kernel d 1 n * kernel (1+d) 0 n := by
    unfold kernel
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by positivity),
      show 1/u = d+d by unfold d; ring,add_mul,Real.exp_add,pow_zero]
    ring
  have hh : kernel d 1 n ≤ 2*u := by
    simpa [d] using (SievePeak.bound hd 1 hn).2
  calc
    _ = Real.exp 1 / u * (kernel d 1 n * (kernel (1+d) 0 n * Λ n)) := by
      rw [← mul_assoc (kernel d 1 n),← he]
      ring
    _ ≤ Real.exp 1 / u * (2*u * (kernel (1+d) 0 n * Λ n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
        (by unfold kernel; positivity)) (by positivity)
    _ = _ := by unfold mass d; field_simp; ring

theorem point (χ : DirichletCharacter ℂ q) (hu : 0 < u) (hH : 0 < H) (m : ℕ)
    (hout : Real.log n ≤ u-H ∨ u+H ≤ Real.log n) :
    ‖atom χ (shape u (m+1)) n‖ ≤ fee u H m * mass (1/(2*u)) n := by
  rcases Nat.eq_zero_or_pos n with h|hn
  · simp [h,atom,mass]
  unfold atom
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (good hu _ _).1,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (mul_le_mul (SieveProfile.tail hu hH m hn hout)
    (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _))
    (by positivity) ((good hu _ _).1.trans (SieveProfile.tail hu hH m hn hout))).trans ?_
  have hd : 0 ≤ decay u H m := (Real.exp_pos _).le
  unfold fee
  rw [mul_right_comm _ (decay u H m),mul_right_comm _ (decay u H m) (mass _ _)]
  exact mul_le_mul_of_nonneg_right (compare hu hn) hd

theorem truncate (χ : DirichletCharacter ℂ q) (hu : 0 < u) (hH : 0 < H) (m : ℕ)
    (hs : SievePage.Small (1/(2*u))) (S : Finset ℕ)
    (hout : ∀ n : ℕ, n ∉ S → Real.log n ≤ u-H ∨ u+H ≤ Real.log n)
    {z : ℂ} (hz : HasSum (atom χ (shape u (m+1))) z) :
    ‖z - ∑ n ∈ S, atom χ (shape u (m+1)) n‖ ≤ fee u H m * (11/10) := by
  let f := atom χ (shape u (m+1))
  let g (n : ℕ) := if n ∈ S then f n else 0
  have he : HasSum g (∑ n ∈ S, f n) := by
    have hh : HasSum g (∑ n ∈ S, g n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => if_neg hn
    rwa [Finset.sum_congr rfl (fun n hn => show g n = f n from if_pos hn)] at hh
  have hp : 0 ≤ fee u H m := by unfold fee decay; positivity
  refine ((hz.sub he).norm_le_of_bounded ((principal hs.pos).mul_left (fee u H m)) ?_).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hs.score_le]) hp)
  intro n
  by_cases hn : n ∈ S
  · have hh := mul_nonneg hp (nonneg hs.pos n)
    simpa [g,f,hn] using hh
  · simp only [g,hn,if_false,sub_zero]
    exact point χ hu hH m (hout n hn)

end BPSW.SieveTail

#check @BPSW.SieveTail.point
#check @BPSW.SieveTail.truncate
#print axioms BPSW.SieveTail.point
#print axioms BPSW.SieveTail.truncate
