import BPSW.ArcWave
import BPSW.ArcOrtho
import BPSW.DyadPhase
import BPSW.FibreCount

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentGrid


open BPSW.ArcNode BPSW.ArcSmooth
variable {k r : ℕ}

def size (k r d : ℕ) := 2^(2*k) * (2^r)^d

instance sizeNZ (k r d : ℕ) : NeZero (size k r d) := ⟨by unfold size; positivity⟩

abbrev Grid (k r : ℕ) := (i : Fin k) → ZMod (size k r (i.val+1))
abbrev Vec (k : ℕ) := Fin k → ℤ

noncomputable def char (x : Grid k r) (y : Vec k) :=
  ∏ i : Fin k, ZMod.stdAddChar (x i * (y i:ZMod (size k r (i.val+1))))

def p (k : ℕ) (n : ℤ) : Vec k := fun i => n^(i.val+1)

noncomputable def value (x : Grid k r) :=
  ∑ n ∈ Finset.Ioc 0 (2^r:ℕ), char x (p k n)

noncomputable def node (k r : ℕ) (c : ℕ → ℝ) : Grid k r :=
  fun i => ↑⌊(size k r (i.val+1):ℝ)*c (i.val+1)⌋

noncomputable def rounded (k r : ℕ) (c : ℕ → ℝ) (d : ℕ) :=
  (⌊(size k r d:ℝ)*c d⌋:ℝ)/(size k r d:ℝ)

theorem norm_char (x : Grid k r) (y : Vec k) : ‖char x y‖ = 1 := by
  simp only [char,norm_prod,ArcOrtho.norm_char,Finset.prod_const_one]

theorem add (x : Grid k r) (y z : Vec k) : char x (y+z) = char x y * char x z := by
  simp only [char,Pi.add_apply,Int.cast_add,mul_add,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem same {c c' : ℕ → ℝ} (he : node k r c = node k r c') :
    FibreCount.Same (2^(2*k)) (2^r) k c c' := by
  intro d hd
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hd
  let i : Fin k := ⟨d-1,by omega⟩
  have hh := congrFun he i
  have hi : i.val+1 = d := by unfold i; simp; omega
  unfold node at hh
  have h := (ZMod.intCast_eq_intCast_iff' _ _ (size k r (i.val+1))).mp hh
  rw [hi] at h
  exact h

private theorem as_sum (c : ℕ → ℝ) (n : ℕ) :
    DyadPhase.phase k c n = ∑ i : Fin k, c (i.val+1) * (n:ℝ)^(i.val+1) := by
  refine Finset.sum_bij' (fun d hd => (⟨d-1,by have := Finset.mem_Ioc.mp hd; omega⟩:Fin k))
    (fun i _ => i.val+1) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_Ioc.mpr ⟨by omega,by omega⟩) ?_ ?_ ?_
  · intro d hd
    exact Nat.sub_add_cancel (Finset.mem_Ioc.mp hd).1
  · intro i _
    exact Fin.ext (by simp)
  intro d hd
  simp [Nat.sub_add_cancel (show 1 ≤ d from (Finset.mem_Ioc.mp hd).1)]

theorem eval (c : ℕ → ℝ) : value (node k r c) = DyadPhase.total k (2^r) (rounded k r c) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [as_sum,e,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  unfold char
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold node p
  rw [ArcWave.eq_exp,rounded]
  congr 1
  push_cast
  ring

end BPSW.MomentGrid

#check @BPSW.MomentGrid.norm_char
#check @BPSW.MomentGrid.add
#check @BPSW.MomentGrid.same
#check @BPSW.MomentGrid.eval
#print axioms BPSW.MomentGrid.norm_char
#print axioms BPSW.MomentGrid.add
#print axioms BPSW.MomentGrid.same
#print axioms BPSW.MomentGrid.eval
