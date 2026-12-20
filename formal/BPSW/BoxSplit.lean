import BPSW.BoxPrice
import BPSW.ScoreFourier
import BPSW.SieveBands
import BPSW.MasterLaw

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.BoxSplit

noncomputable abbrev allPackets (Q : ℕ) := packets Q Q (fun _ => False)

noncomputable def norm (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (i : Packet) :=
  ‖SievePrimitive.sum (F.filter fun u => u.Coprime d) w i‖

noncomputable def error (F : Finset ℕ) (w : ℕ → ℝ) (Q d : ℕ) :=
  (∑ i ∈ allPackets Q with i.1 ∣ d, norm F w d i) / (d.totient:ℝ)

variable {S V : Finset ℕ} {Q d f : ℕ}

theorem nonneg (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (i : Packet) :
    0 ≤ norm F w d i := norm_nonneg _

theorem control (F : Finset ℕ) (w : ℕ → ℝ) (hp : Primes S) (hs : ∀ q ∈ S, 5 ≤ q)
    (Q : ℕ) : Control F w S Q (error F w Q) := by
  refine ⟨hp,hs,fun V _ => div_nonneg
    (Finset.sum_nonneg fun i _ => nonneg F w _ i) (Nat.cast_nonneg _),?_⟩
  intro V hv
  obtain ⟨hi,hq⟩ := mem_box.mp hv
  have hd : 0 < modulus V := Finset.prod_pos fun q h => (hp q (hi h)).pos
  refine ScoreFourier.dist F w hd ((allPackets Q).filter fun i => i.1 ∣ modulus V) ?_
  intro i hl hm hu
  have ha := (Nat.le_of_dvd hd hm).trans hq
  have hr : 0 < modulus (SieveRadical.required Q i.1) :=
    Finset.prod_pos fun p h => (SieveRadical.prime Q i.1 p h).pos
  exact Finset.mem_filter.mpr ⟨SieveBands.mem.mpr ⟨⟨hl,ha⟩,
    ⟨by omega,ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hr 2))⟩,hu,id⟩,hm⟩

theorem split (hp : Primes V) (hf : f ∣ modulus V) :
    f.primeFactors ⊆ V ∧ modulus V / f = modulus (V \ f.primeFactors) ∧
    (2:ℝ)^V.card / (modulus V).totient ≤ fee 4 (V \ f.primeFactors) * (C / Real.sqrt f) := by
  let A := f.primeFactors
  have hh := MasterLaw.squarefree hp
  have hA : A ⊆ V := by
    simpa only [show (modulus V).primeFactors = V from Nat.primeFactors_prod hp] using
      Nat.primeFactors_mono hf hh.ne_zero
  have he : modulus A = f := Nat.prod_primeFactors_of_squarefree (hh.squarefree_of_dvd hf)
  have hd : modulus (V \ A) * f = modulus V := by
    rw [← he]
    exact Finset.prod_sdiff hA
  have hpos : 0 < f := Nat.pos_of_dvd_of_pos hf
    (Finset.prod_pos fun p h => (hp p h).pos)
  refine ⟨hA,?_,(weight hp).trans ?_⟩
  · rw [← hd,Nat.mul_div_cancel _ hpos]
  have hg : fee 4 (V \ A) * fee 4 A = fee 4 V := Finset.prod_sdiff hA
  have hu := root (V := A) (fun p h => hp p (hA h))
  rw [he] at hu
  rw [← hg]
  exact mul_le_mul_of_nonneg_left hu (pos _ _)

theorem column (F : Finset ℕ) (w : ℕ → ℝ) (Q : ℕ) (hp : Primes S) (i : Packet) :
    (∑ V ∈ boxes S Q with i.1 ∣ modulus V,
      (2:ℝ)^V.card / (modulus V).totient * norm F w (modulus V) i) ≤
    ∑ U ∈ S.powerset, fee 4 U * (C / Real.sqrt i.1 * norm F w (modulus U) i) := by
  let P := (boxes S Q).filter fun V => i.1 ∣ modulus V
  let g (V : Finset ℕ) := V \ i.1.primeFactors
  have hh (V) (hv : V ∈ P) := split (V := V)
    (fun p h => hp p ((mem_box.mp (Finset.mem_filter.mp hv).1).1 h)) (Finset.mem_filter.mp hv).2
  have hi : P.image g ⊆ S.powerset := by
    intro U hU
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset.trans
      (mem_box.mp (Finset.mem_filter.mp hv).1).1)
  have hj : Set.InjOn g (P : Set (Finset ℕ)) := by
    intro V hv W hw he
    have hu := congrArg (fun A => A ∪ i.1.primeFactors) he
    dsimp [g] at hu
    rwa [Finset.sdiff_union_of_subset (hh _ hv).1,
      Finset.sdiff_union_of_subset (hh _ hw).1] at hu
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hi (fun V _ _ =>
    mul_nonneg (pos _ _) (mul_nonneg (by unfold C; positivity) (nonneg _ _ _ _))))
  rw [Finset.sum_image hj]
  refine Finset.sum_le_sum fun V hv => ?_
  obtain ⟨_,he,hu⟩ := hh V hv
  refine (mul_le_mul_of_nonneg_right hu (nonneg _ _ _ _)).trans_eq ?_
  rw [mul_assoc,norm,ScoreFourier.reduce F w i (Finset.mem_filter.mp hv).2,he]
  rfl

theorem bound (F : Finset ℕ) (w : ℕ → ℝ) (Q : ℕ) (hp : Primes S) :
    budget S Q (error F w Q) ≤
      ∑ U ∈ S.powerset, fee 4 U *
        ∑ i ∈ allPackets Q, C / Real.sqrt i.1 * norm F w (modulus U) i := by
  have he (V : Finset ℕ) :
      (2:ℝ)^V.card * error F w Q (modulus V) =
        ∑ i ∈ allPackets Q, if i.1 ∣ modulus V then
          (2:ℝ)^V.card / (modulus V).totient * norm F w (modulus V) i else 0 := by
    rw [← Finset.sum_filter,error,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [budget,he,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := S.powerset)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter]
  exact column F w Q hp i

end BPSW.BoxSplit

#check @BPSW.BoxSplit.nonneg
#check @BPSW.BoxSplit.control
#check @BPSW.BoxSplit.split
#check @BPSW.BoxSplit.column
#check @BPSW.BoxSplit.bound
#print axioms BPSW.BoxSplit.nonneg
#print axioms BPSW.BoxSplit.control
#print axioms BPSW.BoxSplit.split
#print axioms BPSW.BoxSplit.column
#print axioms BPSW.BoxSplit.bound
