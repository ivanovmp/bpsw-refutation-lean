import BPSW.SignalPhase
import BPSW.ArcSpectrum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalFactor


open BPSW.SignalPhase BPSW.ArcSpectrum BPSW.ArcBox BPSW.ArcNode

variable {q G : ℕ} [NeZero q] [NeZero G]
  {A S T : Finset ℕ} {Y H V W : ℕ}

theorem split_long (hH : 0 < H) (hV : 0 < V)
    (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v) (c P : ℕ) (D B : ℕ → ℝ)
    (z : ZMod q) (k : ℤ) :
    long c P (H*V) S T D B z k =
      ∑ x : ZMod q, left P H S D x k * right c P V T B z x k := by
  let f (u : ℕ) := (D u:ℂ) * rot P H k u
  let g (x : ZMod q) := ∑ v ∈ T, (B v:ℂ) * twist c z (x*v) * rot P V k v
  have he : long c P (H*V) S T D B z k =
      (∑ u ∈ S, f u * g u) / (↑(H*V:ℕ):ℂ) := by
    unfold long
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hu' : 0 < u := Nat.pos_of_ne_zero fun ht => by have := huv u hu v hv; simp [ht] at this
    have hv' : 0 < v := Nat.pos_of_ne_zero fun ht => by have := huv u hu v hv; simp [ht] at this
    rw [SignalPhase.mul hH hV hu' hv',Complex.ofReal_mul,Nat.cast_mul]
    unfold f
    ring
  rw [he,classify,Finset.sum_div,Nat.cast_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [left,right,div_mul_div_comm]

theorem split_all (hY : 0 < Y) (hW : 0 < W) (ha : ∀ a ∈ A, 0 < a)
    (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v) (c P : ℕ) (r k : ℤ) (D B : ℕ → ℝ) :
    signal P (box A S T) (coeff G q c r D B) (logPt Y W) k / ((Y:ℂ) * W) =
      ∑ z : ZMod q, short G r P Y A z k * long c P W S T D B z k := by
  let f (a : ℕ) := peak G r a * rot P Y k a
  let g (z : ZMod q) :=
    ∑ u ∈ S, ∑ v ∈ T, (↑(D u * B v):ℂ) * twist c z (↑(u*v:ℕ)) * rot P W k (u*v)
  have he : signal P (box A S T) (coeff G q c r D B) (logPt Y W) k =
      ∑ a ∈ A, f a * g a := by
    simp only [signal,box,Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha' => ?_
    unfold g
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have ht : (c:ZMod q) * (val (a,u,v):ZMod q) =
        (c:ZMod q)*a*((↑(u*v:ℕ):ZMod q)-1) := by
      simp only [val,num,base,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      ring
    have hz : e (logPt Y W (a,u,v) / P * k) = rot P Y k a * rot P W k (u*v) := by
      rw [← SignalPhase.mul hY hW (ha a ha') (huv u hu v hv)]
      simp only [rot,logPt,num,base,Nat.cast_mul]
    rw [hz,coeff,ht]
    simp only [wt,f,peak,twist]
    ring
  rw [he,classify,Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => by rw [short,long,div_mul_div_comm]

end BPSW.SignalFactor

#check @BPSW.SignalFactor.split_long
#check @BPSW.SignalFactor.split_all
#print axioms BPSW.SignalFactor.split_long
#print axioms BPSW.SignalFactor.split_all
