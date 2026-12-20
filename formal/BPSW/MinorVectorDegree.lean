import BPSW.MinorDegree

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorVectorDegree


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorDifference BPSW.MinorInfluence BPSW.MinorDegree
variable {α β : Type} {S : Finset ℕ} {f : World P → ℂ}

theorem base (hf : ∀ p ∈ S, ∀ w v, f (splice {p} w v) = f w) : Degree 0 S f := by
  intro p hp
  have h : ave {p} f = f := by
    funext w
    exact (show ave {p} f w = ave {p} (fun _ => f w) w by
      simp only [ave,hf p hp]).trans (congrFun (constant _ _) w)
  rw [Q,h,sub_self]

variable (A : Network α β (World P)) (L : α → Finset ℕ)

def Stable := ∀ x, ∀ p ∈ L x, ∀ w v, A.live x (splice {p} w v) ↔ A.live x w
def Budget (J : ℕ) := ∀ e ∈ arrows A, (L (A.s e) \ L (A.t e)).card ≤ J

theorem step {j J : ℕ} (hs : Stable A L) (hb : Budget A L J)
    (h : ∀ x ∈ A.X, Degree (J*j) (L x) (vec A j x)) (x) (hx : x ∈ A.X) :
    Degree (J*(j+1)) (L x) (vec A (j+1) x) := by
  let g (e : β) (w : World P) := if A.live x w then
    if A.s e = x then A.k e else 0 else 0
  have he : vec A (j+1) x = ∑ e ∈ arrows A, fun w => g e w * vec A j (A.t e) w := by
    funext w
    rw [MinorOrbit.step A j hx,Finset.sum_apply]
    by_cases hl : A.live x w <;> simp [g,hl,ite_mul]
  rw [he,Nat.mul_succ]
  refine MinorDegree.finite _ _ fun e hmem => ?_
  by_cases heq : A.s e = x
  · have ht : A.t e ∈ A.X := (Finset.mem_filter.mp hmem).2.2
    have hle := hb e hmem
    rw [heq] at hle
    exact multiply (enlarge (add_set (h _ ht) (L x)) (Nat.add_le_add_left hle _)) (g e)
      (fun p hp w v => by simp only [g,hs x p hp w v])
  · have eq : (fun w => g e w * vec A j (A.t e) w) = 0 := by
      funext w
      simp [g,heq]
    rw [eq]
    exact MinorDegree.zero _ _

theorem degree {J : ℕ} (hs : Stable A L) (hb : Budget A L J) (j : ℕ) :
    ∀ x ∈ A.X, Degree (J*j) (L x) (vec A j x) := by
  induction j with
  | zero =>
    intro x _
    rw [Nat.mul_zero]
    exact base (fun p hp w v => by simp only [MinorOrbit.first,hs x p hp w v])
  | succ j ih => exact MinorVectorDegree.step A L hs hb ih

theorem influence {J : ℕ} (hs : Stable A L) (hb : Budget A L J) (j : ℕ) :
    (∑ x ∈ A.X, cost (L x) (vec A j x)) ≤ (↑(J*j:ℕ):ℝ)*size A (vec A j) := by
  rw [size,Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => bound (degree A L hs hb j x hx)

end BPSW.MinorVectorDegree

#check @BPSW.MinorVectorDegree.base
#check @BPSW.MinorVectorDegree.step
#check @BPSW.MinorVectorDegree.degree
#check @BPSW.MinorVectorDegree.influence
#print axioms BPSW.MinorVectorDegree.base
#print axioms BPSW.MinorVectorDegree.step
#print axioms BPSW.MinorVectorDegree.degree
#print axioms BPSW.MinorVectorDegree.influence
