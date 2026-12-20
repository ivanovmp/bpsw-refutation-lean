import BPSW.MinorOrbit
import Mathlib.Algebra.BigOperators.Field

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSwapMean


open scoped ComplexConjugate
open BPSW.MinorOrbit

abbrev World (P : Finset ℕ) := (p : ↥P) → Fin (p.val+1)
variable {P : Finset ℕ}

private theorem nz (P : Finset ℕ) : (Fintype.card (World P):ℂ) ≠ 0 := by
  haveI : Nonempty (World P) := ⟨fun _ => 0⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

def splice (S : Finset ℕ) (w v : World P) : World P :=
  fun p => if p.val ∈ S then v p else w p

theorem twice (S : Finset ℕ) (w v : World P) :
    splice S (splice S w v) (splice S v w) = w := by
  funext p
  by_cases hp : p.val ∈ S <;> simp [splice,hp]

def flip (P S : Finset ℕ) : World P × World P ≃ World P × World P :=
  let f (x : World P × World P) := (splice S x.1 x.2,splice S x.2 x.1)
  have h : Function.Involutive f := fun _ => Prod.ext (twice _ _ _) (twice _ _ _)
  ⟨f,f,h,h⟩

theorem exchange (S : Finset ℕ) (f : World P → World P → ℂ) :
    (∑ w, ∑ v, f (splice S w v) w) = ∑ w, ∑ v, f w (splice S w v) := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (flip P S) _ _ fun x => by simp only [flip,Equiv.coe_fn_mk,twice]

theorem preserve (S : Finset ℕ) (f : World P → ℂ) :
    (∑ w, ∑ v, f (splice S w v)) = (∑ w, f w)*(Fintype.card (World P):ℂ) := by
  rw [exchange S (fun w _ => f w)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm]

noncomputable def ave (S : Finset ℕ) (f : World P → ℂ) (w : World P) :=
  (∑ v, f (splice S w v))/(Fintype.card (World P):ℂ)

theorem compose (S T : Finset ℕ) (f : World P → ℂ) :
    ave S (ave T f) = ave (S ∪ T) f := by
  have h (w u v : World P) : splice T (splice S w u) v = splice (S ∪ T) w (splice T u v) := by
    funext p
    by_cases ht : p.val ∈ T <;> by_cases hs : p.val ∈ S <;> simp [splice,ht,hs]
  funext w
  unfold ave
  simp only [h,← Finset.sum_div]
  rw [preserve T (fun u => f (splice (S ∪ T) w u)),mul_div_cancel_right₀ _ (nz P)]

theorem self (S : Finset ℕ) (f g : World P → ℂ) :
    pair (ave S f) g = pair f (ave S g) := by
  simp only [pair,ave,map_div₀,map_sum,map_natCast,div_mul_eq_mul_div,
    mul_div_assoc',Finset.sum_mul,Finset.mul_sum,← Finset.sum_div]
  rw [exchange S (fun w u => conj (f w)*g u)]

theorem swap (S T : Finset ℕ) (f g : World P → ℂ) :
    pair (ave S f) (ave T g) = pair (ave T f) (ave S g) := by
  rw [self,self,compose,compose,Finset.union_comm]

theorem empty (f : World P → ℂ) : ave ∅ f = f := by
  funext w
  have he (v : World P) : splice ∅ w v = w := by funext p; simp [splice]
  simp only [ave,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (nz P)

theorem constant (S : Finset ℕ) (c : ℂ) : ave (P:=P) S (fun _ => c) = fun _ => c := by
  funext w
  simp only [ave,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (nz P)

theorem sub (S : Finset ℕ) (f g : World P → ℂ) : ave S (f-g) = ave S f - ave S g := by
  funext w
  simp only [ave,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]

theorem mul (S : Finset ℕ) (c : ℂ) (f : World P → ℂ) :
    ave S (fun w => c*f w) = fun w => c*ave S f w := by
  funext w
  simp only [ave,← Finset.mul_sum,mul_div_assoc]

theorem sum {ι : Type} (S : Finset ℕ) (I : Finset ι) (f : ι → World P → ℂ) :
    ave S (∑ i ∈ I, f i) = ∑ i ∈ I, ave S (f i) := by
  funext w
  simp only [ave,Finset.sum_apply,← Finset.sum_div]
  rw [Finset.sum_comm]

end BPSW.MinorSwapMean

#check @BPSW.MinorSwapMean.twice
#check @BPSW.MinorSwapMean.exchange
#check @BPSW.MinorSwapMean.preserve
#check @BPSW.MinorSwapMean.compose
#check @BPSW.MinorSwapMean.self
#check @BPSW.MinorSwapMean.swap
#check @BPSW.MinorSwapMean.empty
#check @BPSW.MinorSwapMean.constant
#check @BPSW.MinorSwapMean.sub
#check @BPSW.MinorSwapMean.mul
#check @BPSW.MinorSwapMean.sum
#print axioms BPSW.MinorSwapMean.twice
#print axioms BPSW.MinorSwapMean.exchange
#print axioms BPSW.MinorSwapMean.preserve
#print axioms BPSW.MinorSwapMean.compose
#print axioms BPSW.MinorSwapMean.self
#print axioms BPSW.MinorSwapMean.swap
#print axioms BPSW.MinorSwapMean.empty
#print axioms BPSW.MinorSwapMean.constant
#print axioms BPSW.MinorSwapMean.sub
#print axioms BPSW.MinorSwapMean.mul
#print axioms BPSW.MinorSwapMean.sum
