import BPSW.TagChoice
import Mathlib.Algebra.BigOperators.Fin

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.TagChoice

namespace BPSW.MinorArray

abbrev Arr (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Fin m → Tags I P

abbrev Pick (I : Finset ℕ) (m : ℕ) := ↥I → Fin m

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

def total (A : Arr I P m) := ∏ j, product (A j)

def Unique (A : Arr I P m) := ∀ i : ↥I, Function.Injective (fun j => A j i)

def fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) : Arr I P (m+1) :=
  fun j i => Fin.insertNth (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i) j

@[simp] theorem fill_apply_same (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P)
    (i : ↥I) : fill q X f (q i) i = f i :=
  Fin.insertNth_apply_same (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i)

@[simp] theorem fill_apply_succAbove (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P)
    (i : ↥I) (j : Fin m) : fill q X f ((q i).succAbove j) i = X j i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i) j

theorem total_fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    total (fill q X f) = total X * product f := by
  unfold total TagChoice.product
  calc
    _ = ∏ i : ↥I, ∏ j : Fin (m+1), (fill q X f j i).val := Finset.prod_comm
    _ = ∏ i : ↥I, (f i).val * ∏ j : Fin m, (X j i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_succAbove _ (q i)]
      simp only [fill_apply_same, fill_apply_succAbove]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_comm]
      exact mul_comm _ _

theorem unique_fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    Unique (fill q X f) ↔ Unique X ∧ ∀ i j, X j i ≠ f i := by
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · intro i j k he
      apply Fin.succAbove_right_injective (p := q i)
      apply hn i
      simpa only [fill_apply_succAbove] using he
    · intro i j he
      apply Fin.succAbove_ne (q i) j
      apply hn i
      simpa only [fill_apply_succAbove, fill_apply_same] using he
  · rintro ⟨hx, hf⟩ i j k he
    rcases (q i).eq_self_or_eq_succAbove j with rfl | ⟨r, rfl⟩ <;>
      rcases (q i).eq_self_or_eq_succAbove k with rfl | ⟨s, rfl⟩
    · rfl
    · exact (hf i s (by simpa only [fill_apply_same, fill_apply_succAbove] using he.symm)).elim
    · exact (hf i r (by simpa only [fill_apply_succAbove, fill_apply_same] using he)).elim
    · exact congrArg (q i).succAbove (hx i (by simpa only [fill_apply_succAbove] using he))

theorem fill_bijective (q : Pick I (m+1)) :
    Function.Bijective (fun z : Arr I P m × Tags I P => fill q z.1 z.2) := by
  constructor
  · intro a b he
    refine Prod.ext ?_ ?_
    · funext j i
      have hh := congrFun (congrFun he ((q i).succAbove j)) i
      simpa only [fill_apply_succAbove] using hh
    · funext i
      have hh := congrFun (congrFun he (q i)) i
      simpa only [fill_apply_same] using hh
  · intro A
    refine ⟨(fun j i => A ((q i).succAbove j) i, fun i => A (q i) i), ?_⟩
    funext j i
    rcases (q i).eq_self_or_eq_succAbove j with rfl | ⟨r, rfl⟩
    · exact fill_apply_same _ _ _ _
    · exact fill_apply_succAbove _ _ _ _ _

end BPSW.MinorArray

#check @BPSW.MinorArray.fill_apply_same
#check @BPSW.MinorArray.fill_apply_succAbove
#check @BPSW.MinorArray.total_fill
#check @BPSW.MinorArray.unique_fill
#check @BPSW.MinorArray.fill_bijective
#print axioms BPSW.MinorArray.fill_apply_same
#print axioms BPSW.MinorArray.fill_apply_succAbove
#print axioms BPSW.MinorArray.total_fill
#print axioms BPSW.MinorArray.unique_fill
#print axioms BPSW.MinorArray.fill_bijective
