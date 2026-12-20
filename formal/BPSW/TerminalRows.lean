import BPSW.TerminalProduct

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalRows


theorem cons (x j : ℕ) (f : List ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 x, ∑ l ∈ rows m (j+1), f l) =
      ∑ q ∈ Finset.Icc 1 x, ∑ t ∈ Finset.Icc 1 (x/q), ∑ l ∈ rows t j, f (q::l) := by
  symm
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.1*a.2.1,a.1::a.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q,t,l⟩ h
    simp only [Finset.mem_sigma,Finset.mem_Icc] at h
    obtain ⟨⟨hq,hx⟩,⟨ht,hu⟩,hl⟩ := h
    obtain ⟨he,hp⟩ := (mem ht).mp hl
    have hh := Nat.mul_pos hq ht
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hh,?_⟩,(mem hh).mpr ?_⟩
    · exact (mul_comm q t).le.trans ((Nat.le_div_iff_mul_le hq).mp hu)
    · simp [he,hp]
  · rintro ⟨q,t,l⟩ hl ⟨q',t',l'⟩ hl' he
    simp only [Finset.mem_sigma,Finset.mem_Icc] at hl hl'
    have h := (mem hl.2.1.1).mp hl.2.2
    have h' := (mem hl'.2.1.1).mp hl'.2.2
    have hi : q::l = q'::l' := congrArg (fun z : Σ _m : ℕ, List ℕ => z.2) he
    obtain ⟨rfl,rfl⟩ := List.cons.inj hi
    rw [← h.2,← h'.2]
  · rintro ⟨m,l⟩ h
    simp only [Finset.mem_sigma,Finset.mem_Icc] at h
    obtain ⟨⟨hm,hx⟩,hl⟩ := h
    obtain ⟨he,hp⟩ := (mem hm).mp hl
    cases l with
    | nil => simp at he
    | cons q l =>
      rw [List.prod_cons] at hp
      have hh : 0 < q*l.prod := hp.symm ▸ hm
      have hq := Nat.pos_of_mul_pos_right hh
      have ht := Nat.pos_of_mul_pos_left hh
      refine ⟨⟨q,l.prod,l⟩,?_,?_⟩
      · simp only [Finset.mem_sigma,Finset.mem_Icc]
        exact ⟨⟨hq,(Nat.le_mul_of_pos_right _ ht).trans (hp.le.trans hx)⟩,
          ⟨ht,(Nat.le_div_iff_mul_le hq).mpr ((mul_comm _ _).le.trans (hp.le.trans hx))⟩,
          (mem ht).mpr ⟨Nat.succ.inj he,rfl⟩⟩
      · dsimp only; rw [hp]

theorem flip (x : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 x, ∑ t ∈ Finset.Icc 1 (x/q), f q t) =
      ∑ t ∈ Finset.Icc 1 x, ∑ q ∈ Finset.Icc 1 (x/t), f q t := by
  have he (i : ℕ) (hi : i ∈ Finset.Icc 1 x) :
      Finset.Icc 1 (x/i) = (Finset.Icc 1 x).filter (fun j => j*i ≤ x) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Icc]
    have h := (Finset.mem_Icc.mp hi).1
    rw [← Nat.le_div_iff_mul_le h]
    exact ⟨fun ⟨hl,hu⟩ => ⟨⟨hl,hu.trans (Nat.div_le_self _ _)⟩,hu⟩,
      fun ⟨⟨hl,_⟩,hu⟩ => ⟨hl,hu⟩⟩
  calc
    _ = ∑ q ∈ Finset.Icc 1 x, ∑ t ∈ Finset.Icc 1 x, if t*q ≤ x then f q t else 0 :=
      Finset.sum_congr rfl fun q hq => by rw [he q hq,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [he t ht,Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ => by rw [mul_comm t q]

end BPSW.TerminalRows

#check @BPSW.TerminalRows.cons
#check @BPSW.TerminalRows.flip
#print axioms BPSW.TerminalRows.cons
#print axioms BPSW.TerminalRows.flip
