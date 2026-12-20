import BPSW.MinorIdealSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorOrbit


open BPSW.MinorWord BPSW.MinorIdealSum BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β Ω : Type}

structure Network (α β Ω : Type) where
  X : Finset α
  R : Finset β
  s : β → α
  t : β → α
  k : β → ℂ
  finish : α → Prop
  live : α → Ω → Prop

variable (A : Network α β Ω)
noncomputable def selected (w : Ω) := A.X.filter (fun x => A.live x w)
noncomputable def arrows := usable A.X A.R A.s A.t
noncomputable def vec (j : ℕ) (x : α) (w : Ω) : ℂ :=
  if A.live x w then ((act (selected A w) (kernel A.R A.s A.t A.k))^[j]
    (startVec A.finish)) x else 0

theorem accept (w : Ω) {x : α} : x ∈ selected A w ↔ x ∈ A.X ∧ A.live x w :=
  Finset.mem_filter

theorem inactive {x : α} {w : Ω} (h : ¬A.live x w) (j : ℕ) : vec A j x w = 0 :=
  if_neg h

theorem first (x : α) (w : Ω) :
    vec A 0 x w = if A.live x w then startVec A.finish x else 0 := rfl

private theorem mem {E : Finset α} {e : β} :
    e ∈ usable E A.R A.s A.t ↔ e ∈ A.R ∧ A.s e ∈ E ∧ A.t e ∈ E := Finset.mem_filter

theorem step (j : ℕ) {x : α} (hx : x ∈ A.X) (w : Ω) :
    vec A (j+1) x w = if A.live x w then
      ∑ e ∈ arrows A, if A.s e = x then A.k e * vec A j (A.t e) w else 0
      else 0 := by
  by_cases hp : A.live x w
  · have hs := (accept A w).mpr ⟨hx,hp⟩
    rw [vec,if_pos hp,if_pos hp,Function.iterate_succ_apply',MinorWord.row _ _ hs]
    have sub : usable (selected A w) A.R A.s A.t ⊆ arrows A := by
      intro e he
      obtain ⟨hr,ha,hb⟩ := (mem A).mp he
      exact (mem A).mpr ⟨hr,((accept A w).mp ha).1,((accept A w).mp hb).1⟩
    refine Eq.trans ?_ (Finset.sum_subset sub ?_)
    · refine Finset.sum_congr rfl fun e he => ?_
      have h := ((accept A w).mp ((mem A).mp he).2.2).2
      rw [vec,if_pos h]
    · intro e he hn
      obtain ⟨hr,_,hb⟩ := (mem A).mp he
      by_cases h : A.s e = x
      · have hh : ¬A.live (A.t e) w := fun hl => hn ((mem A).mpr
          ⟨hr,h.symm ▸ hs,(accept A w).mpr ⟨hb,hl⟩⟩)
        rw [if_pos h,inactive A hh,mul_zero]
      · rw [if_neg h]
  rw [inactive A hp,if_neg hp]

variable [Fintype Ω]
noncomputable def sqNorm (f : Ω → ℂ) : ℝ := ∑ w, ‖f w‖^2
noncomputable def size (f : α → Ω → ℂ) : ℝ := ∑ x ∈ A.X, sqNorm (f x)
noncomputable def pair (f g : Ω → ℂ) : ℂ := ∑ w, conj (f w) * g w
noncomputable def bilinear (f g : α → Ω → ℂ) : ℂ :=
  ∑ e ∈ arrows A, A.k e * pair (f (A.s e)) (g (A.t e))

theorem norm (j : ℕ) (v : ℝ) :
    (∑ w, power (selected A w) A.R A.s A.t A.finish A.k v j) =
      v * size A (vec A j) := by
  simp only [power,energy,size,sqNorm,← Finset.mul_sum]
  rw [Finset.sum_comm (s:=A.X)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold selected
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases h : A.live x w <;> simp [vec,selected,h]

theorem identity (j : ℕ) :
    bilinear A (vec A (j+1)) (vec A j) = (size A (vec A (j+1)):ℂ) := by
  let F := vec A (j+1)
  let G := vec A j
  let rowF (x : α) (w : Ω) :=
    ∑ e ∈ arrows A, if A.s e = x then A.k e * G (A.t e) w else 0
  have h (x) (hx : x ∈ A.X) (w : Ω) :
      (‖F x w‖:ℂ)^2 = conj (F x w)*rowF x w := by
    rw [← Complex.conj_mul']
    by_cases hl : A.live x w
    · have he : F x w = rowF x w := (step A j hx w).trans (if_pos hl)
      rw [he]
    · rw [show F x w = 0 from inactive A hl _,map_zero,zero_mul,zero_mul]
  have hi : (size A F:ℂ) = ∑ x ∈ A.X, ∑ w, conj (F x w)*rowF x w := by
    simp only [size,sqNorm,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w _ => h x hx w
  rw [hi]
  simp only [bilinear,pair,rowF,Finset.mul_sum]
  rw [Finset.sum_comm (s:=A.X)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm (s:=A.X)]
  refine Finset.sum_congr rfl fun e he => ?_
  have ha := ((mem A).mp he).2.1
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,if_pos ha,F,G]
  ring

end BPSW.MinorOrbit

#check @BPSW.MinorOrbit.accept
#check @BPSW.MinorOrbit.inactive
#check @BPSW.MinorOrbit.first
#check @BPSW.MinorOrbit.step
#check @BPSW.MinorOrbit.norm
#check @BPSW.MinorOrbit.identity
#print axioms BPSW.MinorOrbit.accept
#print axioms BPSW.MinorOrbit.inactive
#print axioms BPSW.MinorOrbit.first
#print axioms BPSW.MinorOrbit.step
#print axioms BPSW.MinorOrbit.norm
#print axioms BPSW.MinorOrbit.identity
