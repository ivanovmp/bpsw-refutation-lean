import BPSW.SieveTail
import BPSW.SieveChoice

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveDerivative BPSW.SieveProfile BPSW.SieveZero BPSW.SieveChoice
open BPSW.SievePage BPSW.SieveTail

namespace BPSW.SieveLow

variable {u H K : ℝ} {D W R P T m Y₀ Y : ℕ} {except : Family → Prop}

noncomputable def shift (u : ℝ) (m : ℕ) := ((m+1 : ℕ):ℝ) / u

noncomputable def cost (u H K : ℝ) (m R : ℕ) :=
  scale u (m+1) * (((m+1+1).factorial : ℝ) * (2*K) / (SieveLandau.scale R/400)^(m+1+1)) +
    fee u H m * (11/10)

structure Input (u H K : ℝ) (m R Y₀ Y : ℕ) : Prop where
  pos : 0 < u
  width : 0 < H
  top : 0 < K
  small : SievePage.Small (shift u m)
  left : SievePage.Small (1/(2*u))
  gap : shift u m ≤ SieveLandau.scale R / 200
  growth : 16*(R:ℝ) ≤ shift u m * Real.exp K
  outer : ∀ n : ℕ, n ∉ Finset.Ioc Y₀ Y → Real.log n ≤ u-H ∨ u+H ≤ Real.log n

theorem nonneg (h : Input u H K m R Y₀ Y) (ha : SievePage.Small (SieveLandau.scale R)) :
    0 ≤ cost u H K m R := by
  have hp := h.pos
  have ht := h.top
  have hh := ha.pos
  unfold cost scale fee decay
  positivity

theorem bound (h : Input u H K m R Y₀ Y) (s : Plan D W R P T except)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 < q) (ht : q ≤ T) (hi : χ.IsPrimitive)
    (he : ¬except ⟨q,χ⟩) :
    ‖∑ n ∈ Finset.Ioc Y₀ Y, atom χ (shape u (m+1)) n‖ ≤ cost u H K m R := by
  letI : NeZero q := ⟨by omega⟩
  have hh := SievePage.moment s.small h.small h.gap h.top h.growth hq
    (ht.trans s.upper) hi (s.good ⟨q,χ⟩ ht he) (m+1)
  obtain ⟨z,hz,hval⟩ := full χ h.pos (Nat.succ_pos m)
  have he' := truncate χ h.pos h.width m h.left _ h.outer hz
  have hu := h.pos
  refine (norm_le_norm_add_norm_sub z _).trans (add_le_add ?_ he')
  rw [hval]
  exact mul_le_mul_of_nonneg_left hh (by unfold scale; positivity)

end BPSW.SieveLow

#check @BPSW.SieveLow.nonneg
#check @BPSW.SieveLow.bound
#print axioms BPSW.SieveLow.nonneg
#print axioms BPSW.SieveLow.bound
