import BPSW.MinorPower
import Mathlib.Order.Filter.AtTopBot.Basic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open Filter BPSW.MinorPower

namespace BPSW.MinorScale

private theorem padding {J b R v : ℕ} (hb : 2^14 ≤ b) (hR : R^8 ≤ J^8*b)
    (hv : 1 ≤ v) (hbV : b < (v+1)^4) (hJ : (6*J)^200*2^108 ≤ v^92) :
    2*(M b+1)*R ≤ v := by
  obtain ⟨hM₀, _, _, hM, _, _, _, _, _⟩ := sizes hb
  have hMv : 2*(M b+1) ≤ 3*M b := by omega
  have hV : b ≤ (2*v)^4 :=
    hbV.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  calc
    _ ≤ (3*M b*R)^200 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hMv) _
    _ = 3^200*((M b)^100)^2*(R^8)^25 := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 3^200*(2^100*b)^2*(J^8*b)^25 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_left hR _)
    _ = (6*J)^200*b^27 := by ring
    _ ≤ (6*J)^200*((2*v)^4)^27 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV _)
    _ = ((6*J)^200*2^108)*v^108 := by rw [← pow_mul (2*v) 4 27, mul_pow (2 : ℕ) v, mul_assoc]
    _ ≤ v^92*v^108 := Nat.mul_le_mul_right _ hJ
    _ = _ := by rw [← pow_add]

theorem eventual (J d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ b : ℕ in atTop, ∀ R v : ℕ, R^8 ≤ J^8*b → b < (v+1)^4 →
      2*M b*R ≤ n b ∧ 2*(M b+1)*R ≤ v ∧ 512*(n b)^2 ≤ b/d := by
  let t := max ((4*J)^200) (131072*d)
  let u := (6*J)^200*2^108
  filter_upwards [eventually_ge_atTop (2^14 : ℕ), eventually_ge_atTop ((t+1)^7),
    eventually_ge_atTop ((u+1)^4)] with b hb hbN hbV
  intro R v hR hv
  obtain ⟨_, _, _, _, _, _, hn, _, _⟩ := sizes hb
  have ht : t < n b := by
    apply lt_of_not_ge
    intro ht'
    exact hn.not_ge ((Nat.pow_le_pow_left (ht'.trans (Nat.le_succ t)) 7).trans hbN)
  have hu : u < v := by
    apply lt_of_not_ge
    intro hu'
    exact hv.not_ge ((Nat.pow_le_pow_left (Nat.add_le_add_right hu' 1) 4).trans hbV)
  have hJ : (4*J)^200 ≤ (n b)^11 :=
    ((show (4*J)^200 ≤ t from le_max_left _ _).trans ht.le).trans
      (Nat.le_self_pow (by decide : 11 ≠ 0) _)
  have hD : 131072*d ≤ (n b)^5 :=
    ((show 131072*d ≤ t from le_max_right _ _).trans ht.le).trans
      (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  have hU : (6*J)^200*2^108 ≤ v^92 := hu.le.trans (Nat.le_self_pow (by decide : 92 ≠ 0) _)
  exact ⟨dominates hb hR hJ, padding hb hR (by omega) hv hU, space hb hd hD⟩

end BPSW.MinorScale

#check @BPSW.MinorScale.eventual
#print axioms BPSW.MinorScale.eventual
