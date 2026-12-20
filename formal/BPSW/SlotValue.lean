import BPSW.SlotTelescoping
import BPSW.SlotWeight

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MassFilter BPSW.MassRamp BPSW.MassConvolution
open BPSW.SlotReplace BPSW.SlotTelescoping

namespace BPSW.SlotValue


variable {m p R n t w : ℕ}

noncomputable def tests (p R m : ℕ) (j : ℕ) := SlotWeight.g p R j m

private theorem large {l : List ℕ} (ht : ∀ q ∈ l, t ≤ q) : t^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (ht a List.mem_cons_self) (ih (fun q h => ht q (List.mem_cons_of_mem _ h)))

theorem support (hm : 1 < m) (ht : 1 < t) (hx : m ≤ t^n)
    (hu : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R m q = 0)
    {l : List ℕ} (hl : l ∈ orders m) (he : piece p R m l ≠ 0) : l.length ≤ n := by
  have ha := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have hh : ∀ q ∈ l, t ≤ q := by
    intro q hq
    by_contra! h
    have hp := Nat.prime_of_mem_primeFactorsList (ha.mem_iff.mp hq)
    have hz : (l.map (ramp p R m)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨q,hq,hu q hp.pos h.le⟩)
    exact he (by rw [piece,hz,zero_div])
  have hb : l.prod = m := ha.prod_eq.trans (Nat.prod_primeFactorsList (by omega))
  exact (Nat.pow_le_pow_iff_right ht).mp ((large hh).trans (hb.le.trans hx))

theorem value (hm : 1 < m) (ht : 1 < t) (hx : m ≤ t^n) (hR : 0 < R) (hw : w ≤ t)
    (hu : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R m q = 0) :
    (∑ j ∈ Finset.Ico 1 n, T (P w) m (j+1) (tests p R m (j+1))) =
      if m.Prime then 0 else weight p R m := by
  have hs : ∀ j : ℕ, T (P w) m j (tests p R m j) =
      ∑ l ∈ orders m, if l.length = j then piece p R m l else 0 := by
    intro j
    rw [T,pureSum,Finset.sum_mul,← Finset.sum_filter]
    exact SlotWeight.sum_eq hm hR (fun q h h' => hu q h (h'.trans hw)) j
  simp only [hs]
  rw [Finset.sum_comm]
  by_cases hp : m.Prime
  · rw [if_pos hp]
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun j hj => if_neg ?_
    have he := (List.mem_permutations.mp (List.mem_toFinset.mp hl)).length_eq
    rw [Nat.primeFactorsList_prime hp,List.length_singleton] at he
    have := (Finset.mem_Ico.mp hj).1
    omega
  rw [if_neg hp,weight]
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases he : piece p R m l = 0
  · simp [he]
  have hhi := support hm ht hx hu hl he
  have hlo : 2 ≤ l.length := by
    have ha := List.mem_permutations.mp (List.mem_toFinset.mp hl)
    have hb := ha.prod_eq.trans (Nat.prod_primeFactorsList (by omega : m ≠ 0))
    match l with
    | [] => simp at hb; omega
    | [a] =>
      have h := Nat.prime_of_mem_primeFactorsList (ha.mem_iff.mp List.mem_cons_self)
      simp at hb
      exact False.elim (hp (hb ▸ h))
    | _ :: _ :: _ => simp
  rw [Finset.sum_eq_single_of_mem (l.length-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    (fun j _ hj => if_neg (by omega)),if_pos (by omega)]

end BPSW.SlotValue

#check @BPSW.SlotValue.support
#check @BPSW.SlotValue.value
#print axioms BPSW.SlotValue.support
#print axioms BPSW.SlotValue.value
