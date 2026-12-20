import BPSW.SignalPower
import BPSW.ArcTask

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalTask


open BPSW.ArcTask BPSW.ArcNodes BPSW.SignalPower BPSW.ArcTarget

variable {b y H V : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

def majorInput (b Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℕ), (q,c) ∈ centers (b^64) →
    ∀ r ∈ offsets (width (modulus b) (b^64) Y),
      Input (modulus b) q b Y H V (period b) (degree b) c r A S T D B

theorem goal (hb : 32 ≤ b) (hy : y < b) (hH : 0 < H) (hV : 0 < V)
    (ha : ∀ a ∈ A, 2^y ≤ a ∧ a < 2*2^y) (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v)
    (hA : ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (h : majorInput b (2^y) H V A S T D B) :
    Goal (modulus b) b (2^y) (H*V) (period b) (degree b) A S T D B := by
  let Y : ℕ := 2^y
  let G := modulus b
  let P := period b
  let I := centers (b^64)
  let J := offsets (width G (b^64) Y)
  let L := H*V
  let C := ((P:ℝ)/(560*(b:ℝ)^202)) * ((Y:ℝ) * L)^2
  obtain ⟨a,ha',hl,hr⟩ := hA
  obtain ⟨hfac,hG,_,hcut,_⟩ := ArcModulus.bounds hb hy (rfl : 2^b = 2^b)
    (rfl : Y = 2^y) (rfl : b^64 = b^64) (rfl : G = 2*2^b*(b^64).factorial)
    ⟨a,Finset.mem_Ico.mpr (ha a ha'),hl,hr⟩
  have hg : 0 < G := NeZero.pos (modulus b)
  have hy' : 0 < Y := by unfold Y; positivity
  have hb' : 0 < b := by omega
  have hc : ((I.card:ℝ)*J.card)/G ≤ 5*(b:ℝ)^192/Y :=
    ArcTotal.card hg hb' (by omega) hfac hcut
  have he (z : ℕ × ℕ) (hz : z ∈ I) (r : ℤ) (hr : r ∈ J) :
      power (modulus b) Y L P (degree b) A S T D B z r ≤ C := by
    obtain ⟨q,c⟩ := z
    obtain ⟨hq0,hq⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    change 1 ≤ q at hq0
    letI : NeZero q := ⟨by omega⟩
    exact SignalPower.bound hb hq hy' hH hV ha huv (h q c hz r hr)
  unfold Goal
  refine (Finset.sum_le_sum fun z hz => Finset.sum_le_sum (he z hz)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (I.card:ℝ)*(J.card*C) ≤ (G:ℝ)*P*(L:ℝ)^2*Y/(112*(b:ℝ)^10)
  have hs := (div_le_iff₀ (Nat.cast_pos.mpr hg)).mp hc
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hs (by unfold C; positivity)).trans_eq ?_
  unfold C
  field_simp
  ring

end BPSW.SignalTask

#check @BPSW.SignalTask.goal
#print axioms BPSW.SignalTask.goal
