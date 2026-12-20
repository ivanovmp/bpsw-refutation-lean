import BPSW.TwistSeries
import BPSW.PrimeMask

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalanceWave


open scoped LSeries.notation ArithmeticFunction
open LSeries DirichletCharacter BPSW.MasterCrt BPSW.ShortJoin
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}

noncomputable def wave (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else χ n * Complex.exp (-z * ↑(Real.log n))

omit [NeZero q] in
private theorem eqn (g : ℕ → ℝ) (n : ℕ) :
    term (fun n => χ n * (g n:ℂ)) z n = (g n:ℂ) * wave χ z n := by
  by_cases hn : n = 0
  · simp [hn,wave]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term_of_ne_zero hn,wave,if_neg hn,Complex.cpow_def_of_ne_zero hn',
    ← Complex.natCast_log,neg_mul,Complex.exp_neg,mul_comm z]
  ring

theorem basic (hz : 1 < z.re) : HasSum (wave χ z) (LFunction χ z) := by
  rw [LFunction_eq_LSeries χ hz]
  refine (χ.LSeriesSummable_of_one_lt_re hz).hasSum.congr_fun ?_
  intro n
  simpa only [Complex.ofReal_one,mul_one,one_mul] using (eqn χ (z:=z) (fun _ => 1) n).symm

theorem mangoldt (hz : 1 < z.re) :
    HasSum (fun n => (Λ n:ℂ) * wave χ z n) (-logDeriv (LFunction χ) z) := by
  have h := (LSeriesSummable_twist_vonMangoldt χ hz).hasSum
  change HasSum _ (LSeries (↗χ * ↗Λ) z) at h
  rw [LSeries_twist_vonMangoldt_eq χ hz,← deriv_LFunction_eq_deriv_LSeries χ hz,
    ← LFunction_eq_LSeries χ hz,neg_div,← logDeriv_apply] at h
  exact h.congr_fun (fun n => (eqn χ (z:=z) Λ n).symm)

theorem multiple {d : ℕ} (hd : 0 < d) (hz : 1 < z.re) :
    HasSum (fun n : ℕ => if d ∣ n then wave χ z n else 0)
      (wave χ z d * LFunction χ z) := by
  have hi : Function.Injective (fun n : ℕ => d*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  refine (hi.hasSum_iff (fun n hn => if_neg (show ¬d ∣ n from fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩))).mp ?_
  refine ((basic χ hz).mul_left (wave χ z d)).congr_fun ?_
  intro n
  rw [Function.comp_apply,if_pos (dvd_mul_right d n)]
  by_cases hn : n = 0
  · simp [hn,wave]
  rw [wave,wave,wave,if_neg hd.ne',if_neg hn,if_neg (mul_ne_zero hd.ne' hn),
    Nat.cast_mul,map_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

noncomputable def poly (A : Family) (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑ F ∈ A, (-1:ℂ)^F.card * wave χ z (modulus F)

theorem finite {A : Family} (hp : ∀ F ∈ A, Primes F) (hz : 1 < z.re) :
    HasSum (fun n => (eval A (ShortCount.test Nat.primeFactors n):ℂ) * wave χ z n)
      (poly A χ z * LFunction χ z) := by
  let f (F : Finset ℕ) (n : ℕ) := (-1:ℂ)^F.card *
    (if modulus F ∣ n then wave χ z n else 0)
  have he (F : Finset ℕ) (hF : F ∈ A) :
      HasSum (f F) ((-1:ℂ)^F.card * wave χ z (modulus F) * LFunction χ z) := by
    have hd : 0 < modulus F := Finset.prod_pos fun p h => (hp F hF p h).pos
    rw [mul_assoc]
    exact (multiple χ hd hz).mul_left _
  rw [poly,Finset.sum_mul]
  refine (hasSum_sum he).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [f,hn,wave]
  rw [eval,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun F hF => ?_
  have h := Nat.prod_primeFactors_dvd_iff (n:=modulus F) hn
  rw [show (modulus F).primeFactors = F from Nat.primeFactors_prod (hp F hF)] at h
  change modulus F ∣ n ↔ F ⊆ n.primeFactors at h
  simp only [Finset.prod_neg,ShortCount.indicator,← h]
  by_cases hd : modulus F ∣ n <;> simp [f,hd]

end BPSW.BalanceWave

#check @BPSW.BalanceWave.basic
#check @BPSW.BalanceWave.mangoldt
#check @BPSW.BalanceWave.multiple
#check @BPSW.BalanceWave.finite
#print axioms BPSW.BalanceWave.basic
#print axioms BPSW.BalanceWave.mangoldt
#print axioms BPSW.BalanceWave.multiple
#print axioms BPSW.BalanceWave.finite
