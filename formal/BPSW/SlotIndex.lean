import BPSW.SlotRows

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SlotRows

namespace BPSW.SlotIndex


def entry (i : ℕ) (l : List ℕ) := l[i]?.getD 1

def splitAtFactor (d : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, a :: l => d :: (a/d) :: l
  | i+1, a :: l => a :: splitAtFactor d i l

def merge : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, [a] => [a]
  | 0, a :: b :: l => (a*b) :: l
  | i+1, a :: l => a :: merge i l

variable {i d m j : ℕ} {l : List ℕ}

theorem expand (hi : i < l.length) (hd : d ∈ (entry i l).divisors) :
    let a := splitAtFactor d i l
    a.length = l.length+1 ∧ a.prod = l.prod ∧ merge i a = l ∧ entry i a = d := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      have hh : d ∣ x := (Nat.mem_divisors.mp hd).1
      simp only [splitAtFactor,List.length_cons,List.prod_cons,merge,entry,
        List.getElem?_cons_zero,Option.getD_some,← mul_assoc,Nat.mul_div_cancel' hh,and_self]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      simp only [entry,List.getElem?_cons_succ] at hd
      obtain ⟨hl,hp,hm,he⟩ := ih hi hd
      simp only [splitAtFactor,merge,List.length_cons,List.prod_cons,hl,hp,hm]
      exact ⟨trivial,trivial,trivial,he⟩

theorem contract (hi : i+1 < l.length) (h : ∀ x ∈ l, 0 < x) :
    let a := merge i l
    a.length+1 = l.length ∧ a.prod = l.prod ∧ entry i l ∈ (entry i a).divisors ∧
      splitAtFactor (entry i l) i a = l := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp at hi
    | [_] => simp at hi
    | x :: y :: l =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      simp only [merge,entry,List.getElem?_cons_zero,Option.getD_some,List.length_cons,
        List.prod_cons,mul_assoc,splitAtFactor,Nat.mul_div_cancel_left _ hx]
      exact ⟨trivial,trivial,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hx hy).ne'⟩,trivial⟩
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      obtain ⟨hl,hp,hd,hs⟩ := ih hi (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [merge,List.length_cons,List.prod_cons,hp,splitAtFactor]
      exact ⟨congrArg Nat.succ hl,trivial,hd,congrArg (List.cons x) hs⟩

theorem sum_expand (hm : 0 < m) (hi : i < j) (G : List ℕ → ℝ) :
    (∑ l ∈ rows m j, ∑ d ∈ (entry i l).divisors, G (splitAtFactor d i l)) =
      ∑ a ∈ rows m (j+1), G a := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => splitAtFactor t.2 i t.1)
    (fun a _ => ⟨merge i a,entry i a⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨l,d⟩ h
    obtain ⟨hl,hd⟩ := Finset.mem_sigma.mp h
    obtain ⟨he,hp⟩ := (mem hm).mp hl
    obtain ⟨h1,h2,_,_⟩ := expand (l := l) (hi.trans_eq he.symm) hd
    exact (mem hm).mpr ⟨h1.trans (congrArg Nat.succ he),h2.trans hp⟩
  · intro l hl
    obtain ⟨he,hp⟩ := (mem hm).mp hl
    obtain ⟨h1,h2,hd,_⟩ := contract (by omega : i+1 < l.length) (positive hm hl)
    exact Finset.mem_sigma.mpr ⟨(mem hm).mpr ⟨Nat.succ.inj (h1.trans he),h2.trans hp⟩,hd⟩
  · rintro ⟨l,d⟩ h
    obtain ⟨hl,hd⟩ := Finset.mem_sigma.mp h
    have he := ((mem hm).mp hl).1
    obtain ⟨_,_,h1,h2⟩ := expand (l := l) (hi.trans_eq he.symm) hd
    dsimp only
    rw [h1,h2]
  · intro l hl
    have he := ((mem hm).mp hl).1
    exact (contract (by omega : i+1 < l.length) (positive hm hl)).2.2.2

end BPSW.SlotIndex

#check @BPSW.SlotIndex.expand
#check @BPSW.SlotIndex.contract
#check @BPSW.SlotIndex.sum_expand
#print axioms BPSW.SlotIndex.expand
#print axioms BPSW.SlotIndex.contract
#print axioms BPSW.SlotIndex.sum_expand
