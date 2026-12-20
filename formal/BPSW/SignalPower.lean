import BPSW.SignalFactor
import BPSW.SignalBound
import BPSW.ArcTarget

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalPower


open BPSW.SignalPhase BPSW.ArcSpectrum BPSW.ArcGrid BPSW.SignalBound
open BPSW.ArcBox BPSW.ArcNode

variable {q G : ℕ} [NeZero q] [NeZero G]
  {A S T : Finset ℕ} {Y H V b P m : ℕ} {D B : ℕ → ℝ}

omit [NeZero q] in
theorem cap (hY : 0 < Y) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (r : ℤ) (P : ℕ) (z : ZMod q) (k : ℤ) :
    ‖short G r P Y A z k‖ ≤ 1 := by
  let F := A.filter fun a : ℕ => (a:ZMod q) = z
  have h : F ⊆ Finset.Ico Y (2*Y) := fun a hx =>
    Finset.mem_Ico.mpr (ha a (Finset.mem_filter.mp hx).1)
  have he := Finset.card_le_card h
  rw [Nat.card_Ico] at he
  rw [short,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hY),one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,peak,ArcOrtho.norm_char,norm_rot,mul_one,Finset.sum_const,
    nsmul_eq_mul]
  exact_mod_cast (show F.card ≤ Y by omega)

structure Input (G q : ℕ) [NeZero G] [NeZero q] (b Y H V P m c : ℕ) (r : ℤ)
    (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop where
  ordinary : ∀ z : ZMod q,
    (∑ k ∈ freq m, ‖long c P (H*V) S T D B z k‖^2) ≤ (P:ℝ)*6000*(b:ℝ)^300
  prime : ∀ z x : ZMod q, ∀ k ∈ rare b (freq m) (short G r P Y A z),
    ‖left P H S D x k‖ ≤ 1/(b:ℝ)^240
  gram : ∀ z x : ZMod q,
    (∑ k ∈ rare b (freq m) (short G r P Y A z), ‖right c P V T B z x k‖^2) ≤
      (P:ℝ)*(b:ℝ)^6

theorem bound {c : ℕ} {r : ℤ} (hb : 32 ≤ b) (hq : q ≤ b^64)
    (hY : 0 < Y) (hH : 0 < H) (hV : 0 < V)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y) (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v)
    (h : Input G q b Y H V P m c r A S T D B) :
    ArcTarget.power G Y (H*V) P m A S T D B (q,c) r ≤
      ((P:ℝ)/(560*(b:ℝ)^202)) * ((Y:ℝ) * (↑(H*V:ℕ):ℝ))^2 := by
  have he := combine hb hq (short G r P Y A) (long c P (H*V) S T D B)
    (left P H S D) (right c P V T B)
    (fun z k _ => cap hY ha r P z k) h.ordinary
    (fun z => SignalFactor.split_long hH hV huv c P D B z) h.prime h.gram
  simp only [← SignalFactor.split_all hY (Nat.mul_pos hH hV)
    (fun a h => hY.trans_le (ha a h).1) huv c P r _ D B (q := q) (G := G),
    norm_div,norm_mul,Complex.norm_natCast,div_pow,← Finset.sum_div] at he
  simp only [ArcTarget.power,NeZero.ne q,↓reduceDIte]
  exact (div_le_iff₀ (by positivity)).mp he

end BPSW.SignalPower

#check @BPSW.SignalPower.cap
#check @BPSW.SignalPower.bound
#print axioms BPSW.SignalPower.cap
#print axioms BPSW.SignalPower.bound
