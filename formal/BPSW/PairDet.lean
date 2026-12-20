import BPSW.PairFiber
import BPSW.PairExact

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.PairDet

noncomputable def value (S T : Finset ℕ) (D B : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
    if b*(u*v-1) = a*(r*s-1) then (D u*B v)*(D r*B s) else 0

theorem sum {S T : Finset ℕ} {D B : ℕ → ℝ} {a b J : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v-1 < a*(J+1)) :
    (∑ l ∈ Finset.Icc 1 J, PairFiber.F S T D B a l * PairFiber.F S T D B b l) =
      value S T D B a b := by
  let I := Finset.Icc 1 J
  let A := S ×ˢ T
  let M (x : ℕ × ℕ) := x.1*x.2
  let C (x : ℕ × ℕ) := D x.1*B x.2
  let K (a l : ℕ) (x : ℕ × ℕ) := if M x = 1+a*l then C x else 0
  have hF (d l : ℕ) : PairFiber.F S T D B d l = ∑ x ∈ A, K d l x := by
    simp only [PairFiber.F, A, K, M, C, Finset.sum_product]
  have hA (x : ℕ × ℕ) (hx : x ∈ A) : 1 < M x ∧ M x - 1 < a*(J+1) := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hx
    exact h x.1 hu x.2 hv
  have hpoint (x y : ℕ × ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      (∑ l ∈ I, K a l x * K b l y) =
        if b*(M x - 1) = a*(M y - 1) then C x*C y else 0 := by
    calc
      _ = ∑ l ∈ I, (if M x = 1+a*l ∧ M y = 1+b*l then (1:ℝ) else 0) * (C x*C y) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hx' : M x = 1+a*l <;> by_cases hy' : M y = 1+b*l <;> simp [K, hx', hy']
      _ = (∑ l ∈ I, if M x = 1+a*l ∧ M y = 1+b*l then (1:ℝ) else 0) * (C x*C y) :=
        (Finset.sum_mul ..).symm
      _ = _ := by
        rw [show (∑ l ∈ I, if M x = 1+a*l ∧ M y = 1+b*l then (1:ℝ) else 0) =
          if b*(M x - 1) = a*(M y - 1) then 1 else 0 from
          PairExact.sum ha hb hc (hA x hx).1 (hA y hy).1 (hA x hx).2]
        by_cases he : b*(M x - 1) = a*(M y - 1) <;> simp [he]
  calc
    _ = ∑ l ∈ I, ∑ z ∈ A ×ˢ A, K a l z.1 * K b l z.2 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hF a l, hF b l, Finset.sum_product' A A (fun x y => K a l x * K b l y), Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = ∑ z ∈ A ×ˢ A, ∑ l ∈ I, K a l z.1 * K b l z.2 := Finset.sum_comm
    _ = ∑ z ∈ A ×ˢ A, if b*(M z.1 - 1) = a*(M z.2 - 1) then C z.1*C z.2 else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      exact hpoint z.1 z.2 hx hy
    _ = _ := by simp only [value, A, M, C, Finset.sum_product]

end BPSW.PairDet

#check @BPSW.PairDet.sum
#print axioms BPSW.PairDet.sum
