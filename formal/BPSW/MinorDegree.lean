import BPSW.MinorInfluence

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDegree


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorDifference BPSW.MinorInfluence
variable {D E : ℕ} {S T : Finset ℕ} {f : World P → ℂ}

private theorem qzero (p : ℕ) : Q p (0 : World P → ℂ) = 0 := by
  change (0:World P → ℂ) - ave {p} (fun _ => 0) = 0
  rw [constant]
  exact sub_zero _

theorem zero (D : ℕ) (S : Finset ℕ) : Degree (P:=P) D S 0 := by
  induction D generalizing S with
  | zero => exact fun p _ => qzero p
  | succ D ih =>
    intro p _
    rw [qzero]
    exact ih _

theorem diff (h : Degree D S f) (q : ℕ) : Degree D S (Q q f) := by
  induction D generalizing S f with
  | zero =>
    intro p hp
    rw [commute,h p hp,qzero]
  | succ D ih =>
    intro p hp
    rw [commute]
    exact ih (h p hp)

theorem restrict (h : Degree D S f) (hs : T ⊆ S) : Degree D T f := by
  induction D generalizing S T f with
  | zero => exact fun p hp => h p (hs hp)
  | succ D ih => exact fun p hp => ih (h p (hs hp)) (Finset.erase_subset_erase _ hs)

theorem raise (h : Degree D S f) : Degree (D+1) S f := by
  intro p _
  exact restrict (diff h p) (Finset.erase_subset _ _)

theorem enlarge (h : Degree D S f) (hle : D ≤ E) : Degree E S f := by
  induction hle with
  | refl => exact h
  | step _ ih => exact raise ih

theorem insert_one (h : Degree D S f) (q : ℕ) : Degree (D+1) (insert q S) f := by
  induction D generalizing S f with
  | zero =>
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · exact restrict (diff h _) (by intro i hi; simp at hi; tauto)
    · rw [h p h']
      exact zero _ _
  | succ D ih =>
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · exact restrict (diff h _) (by intro i hi; simp at hi; tauto)
    · exact restrict (ih (h p h')) (by intro i hi; simp at hi ⊢; tauto)

theorem extend (h : Degree D S f) (T : Finset ℕ) : Degree (D+T.card) (T ∪ S) f := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert q T hq ih =>
    rw [Finset.card_insert_of_notMem hq,← add_assoc,Finset.insert_union]
    exact insert_one ih q

theorem add_set (h : Degree D S f) (T : Finset ℕ) :
    Degree (D+(T \ S).card) T f := by
  exact restrict (extend h (T \ S)) (by intro i hi; simp [hi])

theorem finite {ι : Type} (I : Finset ι) (g : ι → World P → ℂ)
    (h : ∀ i ∈ I, Degree D S (g i)) : Degree D S (∑ i ∈ I, g i) := by
  have he (p) : Q p (∑ i ∈ I, g i) = ∑ i ∈ I, Q p (g i) := by
    rw [Q,MinorSwapMean.sum,← Finset.sum_sub_distrib]
    rfl
  induction D generalizing S g with
  | zero =>
    intro p hp
    rw [he]
    exact Finset.sum_eq_zero fun i hi => h i hi p hp
  | succ D ih =>
    intro p hp
    rw [he]
    exact ih _ (fun i hi => h i hi p hp) (fun r => by
      rw [Q,MinorSwapMean.sum,← Finset.sum_sub_distrib]; rfl)

theorem multiply (h : Degree D S f) (g : World P → ℂ)
    (hg : ∀ p ∈ S, ∀ w v, g (splice {p} w v) = g w) :
    Degree D S (fun w => g w*f w) := by
  have eq (u : World P → ℂ) (p) (hp : p ∈ S) : Q p (fun w => g w*u w) = fun w => g w*(Q p u w) := by
    funext w
    simp only [Q,Pi.sub_apply,ave,hg p hp,← Finset.mul_sum,mul_sub,mul_div_assoc]
  induction D generalizing S f with
  | zero =>
    intro p hp
    rw [eq f p hp,h p hp]
    funext w
    simp
  | succ D ih =>
    intro p hp
    rw [eq f p hp]
    refine ih (h p hp) (fun r hr => hg r (Finset.mem_of_mem_erase hr)) ?_
    exact fun u r hr => eq u r (Finset.mem_of_mem_erase hr)

end BPSW.MinorDegree

#check @BPSW.MinorDegree.zero
#check @BPSW.MinorDegree.diff
#check @BPSW.MinorDegree.restrict
#check @BPSW.MinorDegree.raise
#check @BPSW.MinorDegree.enlarge
#check @BPSW.MinorDegree.insert_one
#check @BPSW.MinorDegree.extend
#check @BPSW.MinorDegree.add_set
#check @BPSW.MinorDegree.finite
#check @BPSW.MinorDegree.multiply
#print axioms BPSW.MinorDegree.zero
#print axioms BPSW.MinorDegree.diff
#print axioms BPSW.MinorDegree.restrict
#print axioms BPSW.MinorDegree.raise
#print axioms BPSW.MinorDegree.enlarge
#print axioms BPSW.MinorDegree.insert_one
#print axioms BPSW.MinorDegree.extend
#print axioms BPSW.MinorDegree.add_set
#print axioms BPSW.MinorDegree.finite
#print axioms BPSW.MinorDegree.multiply
