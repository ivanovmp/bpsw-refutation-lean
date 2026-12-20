import BPSW.ShortLocal
import Mathlib.Data.Nat.Sqrt

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open Real BPSW.ShortPair BPSW.ShortJoin BPSW.ShortTail BPSW.ShortLocal

namespace BPSW.ShortRange

variable {S : Finset ℕ} {M N z y r : ℕ} {g : ℕ → ℝ}

def relax (a : Pack S M y) (hm : M ≤ N) (hy : y ≤ z) : Pack S N z where
  U := a.U
  B := a.B
  iu := a.iu
  ib := a.ib
  dis := a.dis
  lu := fun W hw => (a.lu W hw).trans hm
  lb := fun W hw => (a.lb W hw).trans (Nat.mul_le_mul hm hy)

theorem adjust (a : Pack S M y) (hm : M ≤ N) (hy : y ≤ z)
    (h : Sandwich a g) : Sandwich (relax a hm hy) g := ⟨h.pos,h.hi,h.lo⟩

theorem step (r : ℕ) : fee (r+1) + fee (r+2) ≤ fee r := by
  unfold fee
  rw [pow_add,pow_add]
  rw [← div_div,← div_div]
  linarith [show 0 < exp 216 / 4^r by positivity]

theorem support (z r : ℕ) :
    z^r * (Nat.sqrt z)^(2*(r+2)+4) ≤ z^(2*r+4) := by
  rw [show 2*(r+2)+4 = 2*(r+4) by omega,pow_mul,show 2*r+4 = r+(r+4) by omega,pow_add z r]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le' z) _)

def Valid (a : Pack S M z) := ∀ f : ℕ → ℝ,
  (∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) → Sandwich a f

/-- Each upper term uses at most r entries in the top square-root
range. The unique correction block has room for one extra factor. -/
theorem build (z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ) (hs : ∀ i ∈ S, 1 < i ∧ i ≤ z)
    (r : ℕ) (hr : Even r) (g : ℕ → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hband : ∀ y : ℕ, 1 ≤ y → ∀ A ⊆ S, (∀ i ∈ A, y < i ∧ i ≤ (y+1)^2) →
      (∑ i ∈ A, g i) ≤ 36) :
    ∃ a : Pack S (z^(2*r+4)) z, Valid a ∧ Error a g (fee r) := by
  induction z using Nat.strong_induction_on generalizing S r with
  | h z ih =>
    have hg' (i) (hi : i ∈ S) : 0 ≤ g i ∧ g i ≤ 1 :=
      ⟨(hg i hi).1,(hg i hi).2.trans (by norm_num)⟩
    by_cases h : z = 1
    · have hsize (i) (hi : i ∈ S) := (hs i hi).2
      have hm : z^r ≤ z^(2*r+4) := Nat.pow_le_pow_right hz (by omega)
      refine ⟨relax (block hz hsize r) hm le_rfl,
        fun f hf => adjust _ _ _ (sandwich hz hsize hr hf),?_⟩
      have hsum : (∑ i ∈ S, g i) ≤ 36 :=
        hband 1 le_rfl S Finset.Subset.rfl fun i hi => ⟨(hs i hi).1,by have := hsize i hi; omega⟩
      exact le_trans (ShortLocal.error hz hsize hr hg hsum)
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right
          (by unfold fee; positivity : 0 ≤ fee (r+2))).trans (step r))
          (let t := sandwich hz hsize hr hg'; t.pos.trans t.hi))
    let y := Nat.sqrt z
    let A := S.filter fun i => y < i
    let B := S.filter fun i => ¬ y < i
    have hy : 1 ≤ y := Nat.sqrt_pos.mpr hz
    have hlt : y < z := Nat.sqrt_lt_self (by omega)
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hb : B ⊆ S := Finset.filter_subset _ _
    have hab : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    have he : A ∪ B = S := Finset.filter_union_filter_not_eq _ _
    have ba (i) (hi : i ∈ A) := (hs i (ha hi)).2
    have ga (i) (hi : i ∈ A) := hg i (ha hi)
    have gb (i) (hi : i ∈ B) := hg i (hb hi)
    have hu : (∑ i ∈ A, g i) ≤ 36 :=
      hband y hy A ha fun i hi => ⟨(Finset.mem_filter.mp hi).2,
        (ba i hi).trans (Nat.lt_succ_sqrt' z).le⟩
    obtain ⟨b,vb,eb⟩ := ih y hlt hy B
      (fun i hi => ⟨(hs i (hb hi)).1,le_of_not_gt (Finset.mem_filter.mp hi).2⟩)
      (r+2) (hr.add (by decide)) gb (fun t ht C hc => hband t ht C (hc.trans hb))
    let a := block hz ba r
    let b' := relax b le_rfl hlt.le
    have va : Valid a := fun _ h => sandwich hz ba hr h
    have vb' : Valid b' := fun f h => adjust b le_rfl hlt.le (vb f h)
    have ea : Error a g (fee (r+1)) := ShortLocal.error hz ba hr ga hu
    have eb' : Error b' g (fee (r+2)) := eb
    let c := merge a b' hab
    have vc : Valid c := by
      intro f hf
      exact combine a b' hab (va f (fun i hi => hf i (Finset.mem_union_left _ hi)))
        (vb' f (fun i hi => hf i (Finset.mem_union_right _ hi)))
    have ec : Error c g (fee (r+1) + fee (r+2)) :=
      errors a b' hab (va g (fun i hi => hg' i (ha hi))) (vb' g (fun i hi => hg' i (hb hi))) ea eb'
    have v := vc g (fun i hi => hg' i (he ▸ hi))
    suffices ∃ d : Pack (A ∪ B) (z^(2*r+4)) z, Valid d ∧ Error d g (fee r) by
      rwa [he] at this
    exact ⟨relax c (support z r) le_rfl,
      fun f hf => adjust _ _ _ (vc f hf),
      le_trans ec (mul_le_mul_of_nonneg_right (step r) (v.pos.trans v.hi))⟩

end BPSW.ShortRange

#check @BPSW.ShortRange.adjust
#check @BPSW.ShortRange.step
#check @BPSW.ShortRange.support
#check @BPSW.ShortRange.build
#print axioms BPSW.ShortRange.adjust
#print axioms BPSW.ShortRange.step
#print axioms BPSW.ShortRange.support
#print axioms BPSW.ShortRange.build
