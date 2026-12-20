import BPSW.SlotJoin

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotReplace BPSW.SlotJoin

namespace BPSW.SlotTelescoping


noncomputable def norm (m j : ℕ) := ((j-1).factorial:ℝ) / Real.log m ^ j

noncomputable def T (P : Weight) (m j : ℕ) (H : Test) := pureSum P m j H * norm m j

noncomputable def level (e : ℝ) (g : ℕ → Test) : ℕ → Test
  | 0 => fun _ => 0
  | 1 => fun _ => -e
  | j+2 => fun l => avg (j+1) (level e g (j+1)) l + g (j+2) l

variable {m j n : ℕ} (P U : Weight) (e : ℝ) (g : ℕ → Test)

noncomputable def V (m j : ℕ) :=
  exchanged P U m j (level e g j) * (norm m j / Real.log m)

noncomputable def E (m j : ℕ) :=
  squares P U m j (level e g j) * (norm m j / Real.log m)

theorem step (hm : 1 < m) (hj : 0 < j) :
    T (first P U j) m j (level e g j) - T P m (j+1) (level e g (j+1)) +
      T P m (j+1) (g (j+1)) = V P U e g m j + E P U e g m j := by
  have hh : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have he : norm m (j+1) = j * (norm m j / Real.log m) := by
    unfold norm
    have hf : j.factorial = j*(j-1).factorial := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact Nat.factorial_succ i
    rw [Nat.add_sub_cancel,hf,Nat.cast_mul,pow_succ]
    ring
  have hl : pureSum P m (j+1) (level e g (j+1)) =
      pureSum P m (j+1) (avg j (level e g j)) + pureSum P m (j+1) (g (j+1)) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp only [pureSum,level,mul_add,Finset.sum_add_distrib]
  rw [V,E,← add_mul,← raw P U (by omega : 0 < m) hj,T,T,T,hl,he,sub_mul]
  have hc : Real.log m * (norm m j / Real.log m) = norm m j :=
    mul_div_cancel₀ _ hh.ne'
  rw [mul_assoc _ (Real.log m),hc]
  ring

theorem anchor (hm : 1 < m) :
    T (first P U 1) m 1 (level e g 1) = -(e * (U m / Real.log m)) := by
  have he : rows m 1 = {[m]} := by
    ext l
    rw [mem (by omega : 0 < m),Finset.mem_singleton]
    constructor
    · rintro ⟨hh,hp⟩
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hh
      simpa using hp
    · rintro rfl; simp
  simp only [T,pureSum,he,Finset.sum_singleton,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,first,ite_true,level,norm,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,pow_one]
  ring

theorem identity (hm : 1 < m) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, T P m (j+1) (g (j+1))) =
      T (first P U n) m n (level e g n) + e * (U m / Real.log m) +
      (∑ j ∈ Finset.Ico 1 n, V P U e g m j) +
      (∑ j ∈ Finset.Ico 1 n, E P U e g m j) := by
  induction n, hn using Nat.le_induction with
  | base => simp [anchor P U e g hm]
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn,Finset.sum_Ico_succ_top hn,Finset.sum_Ico_succ_top hn,ih,
      show first P U (n+1) = P by unfold first; rw [if_neg (by omega)]]
    linarith only [step P U e g hm (show 0 < n by omega)]

end BPSW.SlotTelescoping

#check @BPSW.SlotTelescoping.step
#check @BPSW.SlotTelescoping.anchor
#check @BPSW.SlotTelescoping.identity
#print axioms BPSW.SlotTelescoping.step
#print axioms BPSW.SlotTelescoping.anchor
#print axioms BPSW.SlotTelescoping.identity
