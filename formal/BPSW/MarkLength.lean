import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.MarkLength

def v (k r : ℕ) := (r+k-1)/k

def R (k r : ℕ) : ℕ → ℕ
  | 0 => r
  | j+1 => R k r j - v k (R k r j)

theorem bounds {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    v k r ≤ r ∧ r ≤ v k r*k ∧ v k r*k ≤ r+k := by
  have hk₀ : 0 < k := hk
  have hrk : r ≤ r*k := Nat.le_mul_of_pos_right _ hk₀
  have hdiv : v k r < r+1 := (Nat.div_lt_iff_lt_mul hk₀).2 (by
    rw [Nat.add_mul, one_mul]
    omega)
  have he := Nat.mod_add_div (r+k-1) k
  have hm := Nat.mod_lt (r+k-1) hk₀
  have hlo : r ≤ v k r*k := by
    unfold v
    rw [mul_comm _ k]
    omega
  have hhi : v k r*k ≤ r+k := (Nat.div_mul_le_self (r+k-1) k).trans (Nat.sub_le _ _)
  exact ⟨by omega, hlo, hhi⟩

private theorem below (k r s j : ℕ) : R k r (s+j) ≤ R k r s := by
  induction j with
  | zero => simp
  | succ j ih =>
    change R k r (s+j) - v k (R k r (s+j)) ≤ R k r s
    exact (Nat.sub_le _ _).trans ih

private theorem decrease {k r : ℕ} (hk : 1 ≤ k) (s j : ℕ) :
    j * R k r (s+j) ≤ k*(R k r s - R k r (s+j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let a := R k r (s+j)
    let b := R k r (s+(j+1))
    have ha : a ≤ R k r s := below k r s j
    have hv := bounds hk a
    have he : b+v k a = a := by
      change a-v k a+v k a = a
      exact Nat.sub_add_cancel hv.1
    have hb : b ≤ a := by omega
    change (j+1)*b ≤ k*(R k r s-b)
    calc
      _ = j*b+b := by rw [Nat.add_mul, one_mul]
      _ ≤ j*a + k*v k a := Nat.add_le_add (Nat.mul_le_mul_left _ hb)
        (hb.trans (by rw [mul_comm]; exact hv.2.1))
      _ ≤ k*(R k r s-a)+k*v k a := Nat.add_le_add ih le_rfl
      _ = _ := by
        rw [← Nat.mul_add]
        congr 1
        omega

private theorem half {k r : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    2*R k r (s+k) ≤ R k r s := by
  have h := Nat.le_of_mul_le_mul_left (decrease (r := r) hk s k) (show 0 < k from hk)
  omega

theorem ends {k r : ℕ} (hk : 1 ≤ k) (hr : r < 2^k) : R k r (k^2) = 0 := by
  have steps (j : ℕ) : 2^j * R k r (j*k) ≤ r := by
    induction j with
    | zero => simp [R]
    | succ j ih =>
      have he : (j+1)*k = j*k+k := by rw [Nat.add_mul, one_mul]
      calc
        _ = 2^j * (2*R k r (j*k+k)) := by rw [he, pow_succ, mul_assoc]
        _ ≤ 2^j * R k r (j*k) := Nat.mul_le_mul_left _ (half hk (j*k))
        _ ≤ _ := ih
  rw [pow_two]
  by_contra hn
  exact (not_le_of_gt hr) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans (steps k))

end BPSW.MarkLength

#check @BPSW.MarkLength.bounds
#check @BPSW.MarkLength.ends
#print axioms BPSW.MarkLength.bounds
#print axioms BPSW.MarkLength.ends
