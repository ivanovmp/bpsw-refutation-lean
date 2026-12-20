import BPSW.MassTarget

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MassFilter

namespace BPSW.SlotRows


def lists (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j+1 => (S ×ˢ lists S j).image (fun t => t.1 :: t.2)

def rows (m j : ℕ) := (lists m.divisors j).filter fun l => l.prod = m

variable {m j : ℕ} {l : List ℕ}

private theorem lists_mem (S : Finset ℕ) :
    l ∈ lists S j ↔ l.length = j ∧ ∀ a ∈ l, a ∈ S := by
  induction j generalizing l with
  | zero => cases l <;> simp [lists]
  | succ j ih =>
    cases l with
    | nil => simp [lists]
    | cons a l =>
      simp only [lists,Finset.mem_image,Prod.exists,Finset.mem_product,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons,ih]
      exact ⟨by rintro ⟨_,_,⟨ha,hl,h⟩,rfl,rfl⟩; exact ⟨hl,ha,h⟩,
        fun ⟨hl,ha,h⟩ => ⟨a,l,⟨ha,hl,h⟩,rfl,rfl⟩⟩

theorem mem (hm : 0 < m) : l ∈ rows m j ↔ l.length = j ∧ l.prod = m := by
  rw [rows,Finset.mem_filter,lists_mem]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro a ha
  exact Nat.mem_divisors.mpr ⟨h.2 ▸ List.dvd_prod ha,hm.ne'⟩

theorem prime_rows (hm : 0 < m) :
    (rows m j).filter (fun l => ∀ a ∈ l, a.Prime) =
      (orders m).filter (fun l => l.length = j) := by
  ext l
  simp only [Finset.mem_filter,mem hm,orders,List.mem_toFinset,List.mem_permutations]
  refine ⟨fun h => ⟨Nat.primeFactorsList_unique h.1.2 h.2,h.1.1⟩,?_⟩
  rintro ⟨hl,he⟩
  exact ⟨⟨he,hl.prod_eq.trans (Nat.prod_primeFactorsList hm.ne')⟩,
    fun _ h => Nat.prime_of_mem_primeFactorsList (hl.mem_iff.mp h)⟩

theorem positive (hm : 0 < m) (h : l ∈ rows m j) : ∀ a ∈ l, 0 < a := by
  intro a ha
  obtain ⟨_,he⟩ := (mem hm).mp h
  exact Nat.pos_of_dvd_of_pos (he ▸ List.dvd_prod ha) hm

end BPSW.SlotRows

#check @BPSW.SlotRows.mem
#check @BPSW.SlotRows.prime_rows
#check @BPSW.SlotRows.positive
#print axioms BPSW.SlotRows.mem
#print axioms BPSW.SlotRows.prime_rows
#print axioms BPSW.SlotRows.positive
