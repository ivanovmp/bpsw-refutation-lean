import BPSW.MinorWord
import BPSW.MinorFrameBox

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped Classical
open BPSW.MinorWord

namespace BPSW.MinorWalkNear

private theorem enlarge {V H a b : ℕ} {x y : ℕ × ℕ} (hab : a ≤ b)
    (h : MinorNear.Near V H a x y) : MinorNear.Near V H b x y := by
  unfold MinorNear.Near at h ⊢
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab))))

private theorem near_self (V H a : ℕ) (x : ℕ × ℕ) : MinorNear.Near V H a x x := by
  have hz : MinorNear.det x x = 0 := by unfold MinorNear.det; ring
  simp [MinorNear.Near, hz]

variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α}
variable {P : α → ℕ × ℕ} {V H n : ℕ}

private theorem edge (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    {e : β} (hu : e ∈ usable E R s t) :
    MinorNear.Near V H 1 (P (s e)).swap (P (t e)).swap := by
  obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp hu
  have hswap : MinorNear.det (P (s e)).swap (P (t e)).swap = -MinorNear.det (P (s e)) (P (t e)) := by
    dsimp [MinorNear.det, Prod.swap]
    ring
  refine MinorNear.one (hv' _ hs).1.le (hv' _ ht).1.le ?_
  rw [hswap, Int.natAbs_neg]
  exact he _ hu

theorem near (hv : 0 < V) (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    (p : Word β n) (hp : p ∈ paths E R s t n) (i : Fin (n+1)) :
    MinorNear.Near V H (n+1) (P (s (p i))).swap (P (stop t p)).swap ∧
      MinorNear.Near V H (n+1) (P (t (p i))).swap (P (stop t p)).swap := by
  induction n with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact ⟨edge hv' he ((mem_path.mp hp).1 0), near_self _ _ _ _⟩
  | succ n ih =>
      obtain ⟨huse, hjoin⟩ := mem_path.mp hp
      let tail : Word β n := fun i => p i.succ
      have htail : tail ∈ paths E R s t n :=
        mem_path.mpr ⟨fun i => huse i.succ, fun i => hjoin i.succ⟩
      have hstop : stop t tail = stop t p := rfl
      cases i using Fin.cases with
      | zero =>
          have hj : t (p 0) = s (tail 0) := hjoin 0
          have ht := (ih tail htail 0).1
          rw [← hj, hstop] at ht
          have hmem := (Finset.mem_filter.mp (huse 0)).2.2
          have hmid : 0 < (P (t (p 0))).swap.1 := hv.trans (hv' _ hmem).1
          have hc := MinorNear.add hmid (edge hv' he (huse 0)) ht
          rw [show 1+(n+1) = n+1+1 by omega] at hc
          exact ⟨hc, enlarge (Nat.le_succ _) ht⟩
      | succ i =>
          have htailNear := ih tail htail i
          rw [hstop] at htailNear
          exact ⟨enlarge (Nat.le_succ _) htailNear.1, enlarge (Nat.le_succ _) htailNear.2⟩

theorem bound (hv : 0 < V) (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    (p : Word β n) (hp : p ∈ paths E R s t n) (i : Fin (n+1)) :
    (MinorNear.det (P (stop t p)) (P (s (p i)))).natAbs ≤ 8*(n+1)*H ∧
      (MinorNear.det (P (stop t p)) (P (t (p i)))).natAbs ≤ 8*(n+1)*H := by
  have hu := (mem_path.mp hp).1
  obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp (hu i)
  have he' : stop t p ∈ E := (Finset.mem_filter.mp (hu (Fin.last n))).2.2
  obtain ⟨hstart, hend⟩ := near hv hv' he p hp i
  exact ⟨MinorFrameBox.short _ _ hv (hv' _ hs).2 (hv' _ he').2 hstart,
    MinorFrameBox.short _ _ hv (hv' _ ht).2 (hv' _ he').2 hend⟩

end BPSW.MinorWalkNear

#check @BPSW.MinorWalkNear.near
#check @BPSW.MinorWalkNear.bound
#print axioms BPSW.MinorWalkNear.near
#print axioms BPSW.MinorWalkNear.bound
