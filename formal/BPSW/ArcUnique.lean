import BPSW.ArcShift
import BPSW.ArcPack

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcUnique


open BPSW.ArcBox BPSW.ArcPack BPSW.PairFiber
variable {A S T : Finset ℕ} {D B : ℕ → ℝ} {J : Finset ℤ} {X : ℕ}

private theorem cop {a : ℕ} {p : ℕ × ℕ}
    (h : ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (hf : f S T D B p ≠ 0) : a.Coprime (1+p.2) := by
  by_contra hn
  apply hf
  unfold f F
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  split
  · rename_i he
    rw [one_mul] at he
    exact Classical.byContradiction fun hx => hn (he ▸ h u hu v hv hx)
  · rfl

theorem recover (ha : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (p : ℕ × ℕ) (hp : p ∈ A ×ˢ Finset.Icc 1 X)
    (q : ℕ × ℕ) (hq : q ∈ A ×ˢ Finset.Icc 1 X)
    (hf : f S T D B p ≠ 0) (hg : f S T D B q ≠ 0) (he : n p = n q) : p = q := by
  have hp' := (Finset.mem_product.mp hp).1
  have hq' := (Finset.mem_product.mp hq).1
  have h := Int.ofNat_inj.mp he
  change p.1*(1+p.2) = q.1*(1+q.2) at h
  have hd : p.1 ∣ q.1 :=
    (cop (hc _ hp') hg).dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_right _ _)
  have hd' : q.1 ∣ p.1 :=
    (cop (hc _ hq') hf).dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)
  have h' := Nat.dvd_antisymm hd hd'
  rw [← h'] at h
  exact Prod.ext h' (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (ha _ hp') h))

theorem bound (ha : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (w : ℤ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hJ : ∀ p ∈ A ×ˢ Finset.Icc 1 X, ∀ q ∈ A ×ˢ Finset.Icc 1 X, n p - n q ∈ J) :
    (∑ x ∈ box A S T, ∑ y ∈ box A S T, w ((num x:ℤ) - num y) * (raw D B x * raw D B y)) ≤
      (∑ t ∈ J, w t) * (A.card * ∑ l ∈ Finset.Icc 1 X, (F S T D B 1 l)^2) := by
  rw [ArcPack.double A D B w h]
  refine (ArcShift.bound hw hJ (recover ha hc)).trans_eq ?_
  simp only [Finset.sum_product,f,Finset.sum_const,nsmul_eq_mul]

end BPSW.ArcUnique

#check @BPSW.ArcUnique.recover
#check @BPSW.ArcUnique.bound
#print axioms BPSW.ArcUnique.recover
#print axioms BPSW.ArcUnique.bound
