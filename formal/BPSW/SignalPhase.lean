import BPSW.ArcSmooth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalPhase


open BPSW.ArcNode BPSW.ArcSmooth

noncomputable def rot (P H : ℕ) (k : ℤ) (n : ℕ) : ℂ :=
  e (Real.log ((n:ℝ) / H) / P * k)

theorem norm_rot (P H : ℕ) (k : ℤ) (n : ℕ) : ‖rot P H k n‖ = 1 := norm_e _

theorem mul {H V u v : ℕ} (hH : 0 < H) (hV : 0 < V) (hu : 0 < u) (hv : 0 < v)
    (P : ℕ) (k : ℤ) :
    rot P (H*V) k (u*v) = rot P H k u * rot P V k v := by
  unfold rot
  rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm,Real.log_mul (by positivity) (by positivity),
    add_div,add_mul,e_add]

variable {q G : ℕ} [NeZero q] [NeZero G]

theorem classify (A : Finset ℕ) (f : ℕ → ℂ) (g : ZMod q → ℂ) :
    (∑ a ∈ A, f a * g a) = ∑ z : ZMod q,
        (∑ a ∈ A with (↑(a:ℕ):ZMod q) = z, f a) * g z := by
  simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

noncomputable def peak (G : ℕ) [NeZero G] (r : ℤ) (a : ℕ) :=
  ZMod.stdAddChar ((r:ZMod G) * (-(a:ZMod G)))

noncomputable def twist (c : ℕ) (z x : ZMod q) :=
  ZMod.stdAddChar ((c:ZMod q)*z*(x-1))

noncomputable def short (G : ℕ) [NeZero G] (r : ℤ) (P Y : ℕ) (A : Finset ℕ)
    (z : ZMod q) (k : ℤ) :=
  (∑ a ∈ A with (↑(a:ℕ):ZMod q) = z, peak G r a * rot P Y k a) / (Y:ℂ)

noncomputable def long (c P L : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ)
    (z : ZMod q) (k : ℤ) :=
  (∑ u ∈ S, ∑ v ∈ T, (↑(D u * B v):ℂ) * twist c z (↑(u*v:ℕ)) * rot P L k (u*v)) / (L:ℂ)

noncomputable def left (P H : ℕ) (S : Finset ℕ) (D : ℕ → ℝ)
    (x : ZMod q) (k : ℤ) :=
  (∑ u ∈ S with (↑(u:ℕ):ZMod q) = x, (D u:ℂ) * rot P H k u) / (H:ℂ)

noncomputable def right (c P V : ℕ) (T : Finset ℕ) (B : ℕ → ℝ)
    (z x : ZMod q) (k : ℤ) :=
  (∑ v ∈ T, (B v:ℂ) * twist c z (x*v) * rot P V k v) / (V:ℂ)

end BPSW.SignalPhase

#check @BPSW.SignalPhase.norm_rot
#check @BPSW.SignalPhase.mul
#check @BPSW.SignalPhase.classify
#print axioms BPSW.SignalPhase.norm_rot
#print axioms BPSW.SignalPhase.mul
#print axioms BPSW.SignalPhase.classify
