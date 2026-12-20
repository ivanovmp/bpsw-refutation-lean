import BPSW.SieveWindow
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SieveAverage BPSW.SievePrimitive BPSW.SieveWindow
open BPSW.MasterCrt

namespace BPSW.SieveBands

theorem bad_iff {n D F N : ℕ} {e : ℝ} {w : ℕ → ℝ} {T : Finset ℕ} :
    n ∈ bad T w D F N e ↔ (F < n ∧ n ≤ N) ∧ feasible D n ∧
      ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖ := by
  simp only [bad,Finset.mem_filter,Finset.mem_Ioc]

structure Cover (x F N : ℕ) where
  J : Finset ℕ
  R : ℕ → ℕ
  Q : ℕ → ℕ
  pos : ∀ j ∈ J, 0 < R j
  size : ∀ j ∈ J, Q j ^ 3 ≤ x^j
  covers : ∀ n : ℕ, F < n → n ≤ N → ∃ j ∈ J, R j ≤ n ∧ n ≤ Q j

variable {T : Finset ℕ} {w : ℕ → ℝ} {D F N x Y : ℕ} {L e : ℝ}

noncomputable def high (s : Cover x F N) (D Z Y : ℕ) (L e : ℝ) :=
  ∑ j ∈ s.J, cap D Z Y x j (s.R j) L e

theorem upper (s : Cover x F N) (hp : Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hY : 0 < Y) (hw : ∀ a ∈ T, w a ≠ 0 → Y < a ∧ |w a| ≤ L/(a:ℝ))
    (he : 0 < e) (D Z : ℕ) :
    budget D (bad T w D F N e) id (fun _ => (Z : ℝ)) ≤ high s D Z Y L e := by
  let B := bad T w D F N e
  let f (n : ℕ) := ((D:ℝ)/n)^(1/8:ℝ) * Z
  let test (j n : ℕ) := s.R j ≤ n ∧ n ≤ s.Q j
  calc
    _ ≤ ∑ n ∈ B, ∑ j ∈ s.J, if test j n then f n else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := (bad_iff.mp hn).1
      obtain ⟨j,hj,hh⟩ := s.covers n hl hu
      have hn' (k) (_ : k ∈ s.J) : 0 ≤ if test k n then f n else 0 := by
        unfold f
        split <;> positivity
      have h := Finset.single_le_sum hn' hj
      rw [if_pos (show test j n from hh)] at h
      exact h
    _ ≤ high s D Z Y L e := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.sum_filter]
      exact slice hp hx hX hY hw he j Z (s.size j hj) (Finset.filter_subset _ _)
        (s.pos j hj) (fun _ hn => (Finset.mem_filter.mp hn).2)

noncomputable def packets (D F : ℕ) (except : Packet → Prop) : Finset Packet :=
  ((Finset.Ioc 1 F).sigma fun n => (Finset.univ : Finset (DirichletCharacter ℂ n))).filter
    fun i => feasible D i.1 ∧ i.2.IsPrimitive ∧ ¬except i

theorem mem {i : Packet} {except : Packet → Prop} :
    i ∈ packets D F except ↔
      (1 < i.1 ∧ i.1 ≤ F) ∧ feasible D i.1 ∧ i.2.IsPrimitive ∧ ¬except i := by
  simp [packets]

noncomputable def value (T : Finset ℕ) (w : ℕ → ℝ) (i : Packet) :=
  ‖SievePrimitive.sum T w i‖

theorem raw (T : Finset ℕ) (w : ℕ → ℝ) (D F N : ℕ) (he : 0 ≤ e)
    (except : Packet → Prop) :
    RawBound T w D N (packets D F except) (value T w) (bad T w D F N e) e except := by
  intro i hi hf hn hp hex hb
  by_cases h : i.fst ≤ F
  · rw [SieveBound.charge,if_pos (mem.mpr ⟨⟨hi,h⟩,hf,hp,hex⟩)]
    exact le_add_of_nonneg_right he
  rw [SieveBound.charge,if_neg (fun hm => h (mem.mp hm).1.2),zero_add]
  exact le_of_not_gt fun hh => hb (bad_iff.mpr
    ⟨⟨lt_of_not_ge h,hn⟩,hf,i.snd,hp,hh⟩)

end BPSW.SieveBands

#check @BPSW.SieveBands.upper
#check @BPSW.SieveBands.mem
#check @BPSW.SieveBands.raw
#print axioms BPSW.SieveBands.upper
#print axioms BPSW.SieveBands.mem
#print axioms BPSW.SieveBands.raw
