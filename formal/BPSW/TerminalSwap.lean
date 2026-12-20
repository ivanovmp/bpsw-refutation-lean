import BPSW.SlotAxis
import Mathlib.Data.List.FinRange

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.TerminalSwap

def swap (i j : ℕ) (l : List ℕ) : List ℕ :=
  if h : i < l.length ∧ j < l.length then
    List.ofFn (l.get ∘ Equiv.swap (⟨i, h.1⟩ : Fin l.length) ⟨j, h.2⟩)
  else l

variable {i j k : ℕ} {l : List ℕ}

private theorem fin_swap_val {n : ℕ} (hi : i < n) (hj : j < n) (k : Fin n) :
    (Equiv.swap (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ k).val = Equiv.swap i j k.val := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

theorem perm (hi : i < l.length) (hj : j < l.length) : (swap i j l).Perm l := by
  rw [swap, dif_pos ⟨hi, hj⟩]
  simpa only [List.ofFn_get] using
    (Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩).ofFn_comp_perm l.get

private theorem entry_eq_elem (hk : k < l.length) : SlotIndex.entry k l = l[k] := by
  simp [SlotIndex.entry, List.getElem?_eq_getElem hk]

private theorem entry_ofFn {n : ℕ} (f : Fin n → ℕ) (hk : k < n) :
    SlotIndex.entry k (List.ofFn f) = f ⟨k, hk⟩ := by
  have h : k < (List.ofFn f).length := by simpa using hk
  rw [entry_eq_elem h, List.getElem_ofFn]

private theorem swap_lt (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    Equiv.swap i j k < l.length := by
  rw [← fin_swap_val hi hj ⟨k, hk⟩]
  exact (Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩ ⟨k, hk⟩).isLt

theorem entry (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    SlotIndex.entry k (swap i j l) = SlotIndex.entry (Equiv.swap i j k) l := by
  rw [swap, dif_pos ⟨hi, hj⟩, entry_ofFn _ hk, entry_eq_elem (swap_lt hi hj hk)]
  exact congrArg l.get (Fin.ext (fin_swap_val hi hj ⟨k, hk⟩))

theorem involutive (hi : i < l.length) (hj : j < l.length) :
    swap i j (swap i j l) = l := by
  have hlen := (perm hi hj).length_eq
  have hi' : i < (swap i j l).length := by omega
  have hj' : j < (swap i j l).length := by omega
  refine List.ext_getElem ((perm hi' hj').length_eq.trans hlen) fun k hk hk' => ?_
  rw [← entry_eq_elem hk, ← entry_eq_elem hk']
  rw [entry hi' hj' (by omega : k < (swap i j l).length)]
  rw [entry hi hj (swap_lt hi hj hk'), Equiv.swap_apply_self]

theorem sum_eq {m n : ℕ} (hm : 0 < m) (hi : i < n) (hj : j < n)
    (P : ℕ → ℝ) (f : List ℕ → ℝ) :
    (∑ l ∈ SlotRows.rows m n, (l.map P).prod * f (swap i j l)) =
      ∑ l ∈ SlotRows.rows m n, (l.map P).prod * f l := by
  let S := SlotRows.rows m n
  have hbounds (a : List ℕ) (ha : a ∈ S) : i < a.length ∧ j < a.length := by
    have hlen := ((SlotRows.mem hm).mp ha).1
    omega
  have hperm (a : List ℕ) (ha : a ∈ S) : (swap i j a).Perm a :=
    perm (hbounds a ha).1 (hbounds a ha).2
  have hmem (a : List ℕ) (ha : a ∈ S) : swap i j a ∈ S := by
    obtain ⟨hlen, hp⟩ := (SlotRows.mem hm).mp ha
    exact (SlotRows.mem hm).mpr
      ⟨(hperm a ha).length_eq.trans hlen, (hperm a ha).prod_eq.trans hp⟩
  have hinv (a : List ℕ) (ha : a ∈ S) : swap i j (swap i j a) = a :=
    involutive (hbounds a ha).1 (hbounds a ha).2
  calc
    _ = ∑ a ∈ S, ((swap i j a).map P).prod * f (swap i j a) := by
      exact Finset.sum_congr rfl fun a ha =>
        congrArg (· * f (swap i j a)) ((hperm a ha).map P).prod_eq.symm
    _ = _ := Finset.sum_bij' (fun a _ => swap i j a) (fun a _ => swap i j a)
      hmem hmem hinv hinv (fun _ _ => rfl)

end BPSW.TerminalSwap

#check @BPSW.TerminalSwap.perm
#check @BPSW.TerminalSwap.entry
#check @BPSW.TerminalSwap.involutive
#check @BPSW.TerminalSwap.sum_eq
#print axioms BPSW.TerminalSwap.perm
#print axioms BPSW.TerminalSwap.entry
#print axioms BPSW.TerminalSwap.involutive
#print axioms BPSW.TerminalSwap.sum_eq
