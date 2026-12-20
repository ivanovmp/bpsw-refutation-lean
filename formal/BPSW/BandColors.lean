import BPSW.MarkColor

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter 

namespace BPSW.BandColors


variable {S : Finset ℕ} {f c : ℕ → ℕ} {K : ℕ}

theorem congr (hf : ∀ i ∈ S, f i ≡ c i [MOD 6]) :
    (∏ i ∈ S, f i) ≡ ∏ i ∈ S, c i [MOD 6] := by
  induction S using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem signs (hc : ∀ i ∈ S, c i = 1 ∨ c i = 5) :
    (∏ i ∈ S, c i) ≡ 1 [MOD 6] ∨ (∏ i ∈ S, c i) ≡ 5 [MOD 6] := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl (Nat.ModEq.refl _)
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have hh := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    rcases hc i (Finset.mem_insert_self _ _) with h|h
    · rwa [h,one_mul]
    rw [h]
    rcases hh with hh|hh
    · exact Or.inr ((hh.mul_left 5).trans (by decide))
    · exact Or.inl ((hh.mul_left 5).trans (by decide))

theorem choose (hK : Even K) (hc : ∀ i ≤ K, c i = 1 ∨ c i = 5) :
    ∃ I : Finset ℕ, I ⊆ Finset.range (K+1) ∧ I.card = K ∧
      (∏ i ∈ I, c i) ≡ 1 [MOD 6] := by
  let S := Finset.range (K+1)
  have hc' (i : ℕ) (hi : i ∈ S) := hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hh : ∃ i ∈ S, (∏ j ∈ S, c j) ≡ c i [MOD 6] := by
    by_contra hn
    rcases signs hc' with he|he
    · have h5 (i : ℕ) (hi : i ∈ S) : c i = 5 :=
        (hc' i hi).resolve_left fun h => hn ⟨i,hi,by rw [h]; exact he⟩
      have ht : (∏ j ∈ S, c j) = 5^(K+1) := by
        rw [Finset.prod_congr rfl (show ∀ j ∈ S, c j = (fun _ : ℕ => 5) j from h5),Finset.prod_const,Finset.card_range]
      rw [ht,pow_succ] at he
      obtain ⟨t,ht'⟩ := hK
      rw [ht',← two_mul, pow_mul] at he
      have h := ((show (5:ℕ)^2 ≡ 1 [MOD 6] by decide).pow t).mul_right 5
      rw [one_pow,one_mul] at h
      exact (by decide : ¬ (5:ℕ) ≡ 1 [MOD 6]) (h.symm.trans he)
    · have h1 (i : ℕ) (hi : i ∈ S) : c i = 1 :=
        (hc' i hi).resolve_right fun h => hn ⟨i,hi,by rw [h]; exact he⟩
      rw [Finset.prod_eq_one h1] at he
      exact (by decide : ¬ (1:ℕ) ≡ 5 [MOD 6]) he
  obtain ⟨i,hi,he⟩ := hh
  refine ⟨S.erase i,Finset.erase_subset _ _,?_,?_⟩
  · rw [Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]
  rw [← Finset.mul_prod_erase S c hi] at he
  have ht : Nat.Coprime 6 (c i) := by
    rcases hc' i hi with h|h <;> rw [h] <;> decide
  exact Nat.ModEq.cancel_left_of_coprime ht (he.trans (by rw [mul_one]))

end BPSW.BandColors

#check @BPSW.BandColors.congr
#check @BPSW.BandColors.choose
#print axioms BPSW.BandColors.congr
#print axioms BPSW.BandColors.choose
