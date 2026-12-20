import BPSW.MinorAction
import BPSW.MinorNear

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSupport


open BPSW.MinorAction BPSW.MinorNear
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H : ℕ}

noncomputable def fibre (P : α → Pos) (p : Pos) (x : α) : ℂ := if P x = p then 1 else 0

noncomputable def rows (E : Finset α) (K : α → α → ℂ) (P : α → Pos) (q : ℕ) (x : α) : Finset Pos :=
  (E.image P).filter fun p => (act E K)^[q] (fibre P p) x ≠ 0

structure Geometry (E : Finset α) (K : α → α → ℂ) (P : α → Pos) (U H : ℕ) : Prop where
  pos : 0 < U
  range : ∀ x ∈ E, U ≤ (P x).1 ∧ (P x).1 ≤ 16*U
  prim : ∀ x ∈ E, (P x).1.Coprime (P x).2
  step : ∀ x ∈ E, ∀ y ∈ E, K x y ≠ 0 → (det (P x) (P y)).natAbs ≤ 2*H

theorem expand {f : α → ℂ} {F : Pos → ℂ} (hf : ∀ x ∈ E, f x = F (P x))
    (K : α → α → ℂ) (q : ℕ) (x : α) (hx : x ∈ E) :
    (act E K)^[q] f x =
      ∑ p ∈ E.image P, F p * (act E K)^[q] (fibre P p) x := by
  induction q generalizing x with
  | zero =>
    simp [fibre,hf x hx,Finset.mem_image_of_mem P hx]
  | succ q ih =>
    simp only [Function.iterate_succ_apply',act]
    rw [Finset.sum_congr (s₂:=E) rfl (fun y hy => congrArg (K x y * ·) (ih y hy))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem near (h : Geometry E K P U H) {p : Pos} (q : ℕ) (x : α) (hx : x ∈ E)
    (hn : (act E K)^[q] (fibre P p) x ≠ 0) : Near U H q (P x) p := by
  induction q generalizing x with
  | zero =>
    have he : P x = p := by by_contra hh; simp [fibre,hh] at hn
    rw [← he]
    simp [Near,det,mul_comm]
  | succ q ih =>
    rw [Function.iterate_succ_apply',act] at hn
    obtain ⟨y,hy,hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hxy
    rw [add_comm]
    exact MinorNear.add (h.pos.trans_le (h.range y hy).1)
      (one (h.range x hx).1 (h.range y hy).1 (h.step x hx y hy hab)) (ih y hy hc)

theorem card (h : Geometry E K P U H) (q : ℕ) (x : α) (hx : x ∈ E) :
    (rows E K P q x).card ≤ 16*(1024*q*H+1) := by
  refine MinorNear.card U H q (P x) _ h.pos (h.prim x hx) (h.range x hx) ?_
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨(h.range y hy).1,(h.range y hy).2,near h q x hx hn⟩

end BPSW.MinorSupport

#check @BPSW.MinorSupport.expand
#check @BPSW.MinorSupport.near
#check @BPSW.MinorSupport.card
#print axioms BPSW.MinorSupport.expand
#print axioms BPSW.MinorSupport.near
#print axioms BPSW.MinorSupport.card
