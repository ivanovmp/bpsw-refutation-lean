import BPSW.MarkNewton
import BPSW.MarkCancel
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators
open BPSW.MarkNewton

namespace BPSW.MarkCode

def code {k : ℕ} (v h : ℕ) (y : Fin k → ℤ) (i : Fin k) : ℤ :=
  (coeff y (i.val+1) % (2 : ℤ)^(v*k)) / (2 : ℤ)^(v*(i.val+1)-h)

theorem range {k : ℕ} (v h : ℕ) (y : Fin k → ℤ) (i : Fin k) :
    0 ≤ code v h y i ∧ code v h y i < (2 : ℤ)^(v*(k-(i.val+1))+h) := by
  let d := i.val+1
  let Q : ℤ := 2^(v*k)
  let M : ℤ := 2^(v*d-h)
  have hQ : 0 < Q := by unfold Q; positivity
  have hM : 0 < M := by unfold M; positivity
  have hd : d ≤ k := i.isLt
  have hprod : v*k = v*d+v*(k-d) := by
    rw [← Nat.mul_add, show d+(k-d)=k by omega]
  have hexp : v*k ≤ (v*(k-d)+h)+(v*d-h) := by omega
  change 0 ≤ (coeff y d % Q)/M ∧ (coeff y d % Q)/M < (2 : ℤ)^(v*(k-d)+h)
  refine ⟨Int.ediv_nonneg (Int.emod_nonneg _ hQ.ne') hM.le, (Int.ediv_lt_iff_lt_mul hM).2 ?_⟩
  refine (Int.emod_lt_of_pos _ hQ).trans_le ?_
  unfold Q M
  rw [← pow_add]
  exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hexp

private theorem sum_modEq {α : Type*} (F : Finset α) {f g : α → ℤ} {Q : ℤ}
    (h : ∀ j ∈ F, f j ≡ g j [ZMOD Q]) :
    (∑ j ∈ F, f j) ≡ (∑ j ∈ F, g j) [ZMOD Q] := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem quotient_modEq {Q M a b : ℤ} (hMQ : M ∣ Q)
    (hc : (a % Q)/M = (b % Q)/M) (hm : a ≡ b [ZMOD M]) :
    a ≡ b [ZMOD Q] := by
  have hsmall : a%Q ≡ b%Q [ZMOD M] :=
    ((Int.mod_modEq a Q).of_dvd hMQ).trans (hm.trans ((Int.mod_modEq b Q).of_dvd hMQ).symm)
  change a%Q = b%Q
  have ha := Int.emod_add_ediv_mul (a%Q) M
  have hb := Int.emod_add_ediv_mul (b%Q) M
  rw [hsmall.eq, hc] at ha
  exact ha.symm.trans hb

private theorem newton_pair {k d : ℕ} {y y' : Fin k → ℤ} {Q : ℤ}
    (hc : ∀ j ≤ d, coeff y j ≡ coeff y' j [ZMOD Q])
    (hp : ∀ j ≤ d, power y j ≡ power y' j [ZMOD Q]) :
    (↑(d+1 : ℕ) : ℤ)*coeff y (d+1) + power y (d+1) ≡
      (↑(d+1 : ℕ) : ℤ)*coeff y' (d+1) + power y' (d+1) [ZMOD Q] := by
  have he (w : Fin k → ℤ) : (↑(d+1 : ℕ) : ℤ)*coeff w (d+1) + power w (d+1) =
      -(∑ j ∈ Finset.range d, power w (j+1)*coeff w (d-j)) := by
    linarith only [newton w d]
  rw [he y, he y']
  apply Int.ModEq.neg
  exact sum_modEq (Finset.range d) fun j hj =>
    (hp (j+1) (Finset.mem_range.mp hj)).mul (hc (d-j) (Nat.sub_le d j))

theorem coeff_modEq {k v h : ℕ} {y y' : Fin k → ℤ} (hk : k < 2^h)
    (hc : code v h y = code v h y')
    (hp : ∀ d : ℕ, 1 ≤ d → d ≤ k → power y d ≡ power y' d [ZMOD (2 : ℤ)^(v*d)])
    {d : ℕ} (hd : d ≤ k) :
    coeff y d ≡ coeff y' d [ZMOD (2 : ℤ)^(v*k)] := by
  have both (e : ℕ) : e ≤ k →
      (coeff y e ≡ coeff y' e [ZMOD (2 : ℤ)^(v*k)]) ∧
      (power y e ≡ power y' e [ZMOD (2 : ℤ)^(v*k)]) := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      intro he
      cases e with
      | zero => simp [coeff, MarkNewton.zero, power]
      | succ d =>
        have hPair := newton_pair (d := d) (y := y) (y' := y') (Q := (2 : ℤ)^(v*k))
          (fun j hj => (ih j (by omega) (by omega)).1)
          (fun j hj => (ih j (by omega) (by omega)).2)
        have hmodulus : (2 : ℤ)^(v*(d+1)) ∣ (2 : ℤ)^(v*k) :=
          pow_dvd_pow _ (Nat.mul_le_mul_left v he)
        have hpow := hp (d+1) (by omega) he
        have hmul := hpow.add_right_cancel (hPair.of_dvd hmodulus)
        have hsub : (2 : ℤ)^(v*(d+1)) ∣ (↑(d+1 : ℕ) : ℤ)*(coeff y' (d+1)-coeff y (d+1)) := by
          rw [mul_sub]
          exact hmul.dvd
        have hndvd : ¬(2 : ℤ)^h ∣ (↑(d+1 : ℕ) : ℤ) := by
          intro hdiv
          have hNat : (2 : ℕ)^h ∣ d+1 := by exact_mod_cast hdiv
          exact (not_le_of_gt (show d+1 < 2^h from he.trans_lt hk)) (Nat.le_of_dvd (by omega) hNat)
        have hsmall : coeff y (d+1) ≡ coeff y' (d+1) [ZMOD (2 : ℤ)^(v*(d+1)-h)] :=
          Int.modEq_iff_dvd.mpr (MarkCancel.cancel hsub hndvd)
        let i : Fin k := ⟨d, by omega⟩
        have hCode : (coeff y (d+1) % (2 : ℤ)^(v*k))/(2 : ℤ)^(v*(d+1)-h) =
            (coeff y' (d+1) % (2 : ℤ)^(v*k))/(2 : ℤ)^(v*(d+1)-h) := congrFun hc i
        have hCoeff : coeff y (d+1) ≡ coeff y' (d+1) [ZMOD (2 : ℤ)^(v*k)] :=
          quotient_modEq ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hmodulus) hCode hsmall
        exact ⟨hCoeff, (hCoeff.mul_left _).add_left_cancel hPair⟩
  exact (both d hd).1

theorem dvd_product {k v h : ℕ} {y y' : Fin k → ℤ} (hk : k < 2^h)
    (hc : code v h y = code v h y')
    (hp : ∀ d : ℕ, 1 ≤ d → d ≤ k → power y d ≡ power y' d [ZMOD (2 : ℤ)^(v*d)])
    (i₀ : Fin k) : (2 : ℤ)^(v*k) ∣ ∏ i, (y' i₀-y i) := by
  let z := y' i₀
  have h : (∏ i, (z-y i)) ≡ (∏ i, (z-y' i)) [ZMOD (2 : ℤ)^(v*k)] := by
    rw [eval, eval]
    exact sum_modEq (Finset.range (k+1)) fun d hd =>
      (coeff_modEq hk hc hp (by have := Finset.mem_range.mp hd; omega)).mul_right (z^(k-d))
  have hzero : (∏ i : Fin k, (z-y' i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (show z-y' i₀ = 0 from sub_self _)
  rw [hzero] at h
  exact Int.modEq_zero_iff_dvd.mp h

end BPSW.MarkCode

#check @BPSW.MarkCode.range
#check @BPSW.MarkCode.coeff_modEq
#check @BPSW.MarkCode.dvd_product
#print axioms BPSW.MarkCode.range
#print axioms BPSW.MarkCode.coeff_modEq
#print axioms BPSW.MarkCode.dvd_product
