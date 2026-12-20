import BPSW.MinorBand
import BPSW.MinorTrial

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open Filter BPSW.BandGrid BPSW.BandFamily

namespace BPSW.MinorNumbers

private theorem first {b J y : ℕ} (h : b^(2*(J+230)) ≤ 2^y) :
    b^J * 2^((y+4)/5) * b^230 ≤ 2 * 2^((7*y+9)/10) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  have hb : (b^(J+230))^2 ≤ 2^y := by
    rwa [← pow_mul, mul_comm (J+230) 2]
  have hy : y+2*((y+4)/5) ≤ 2*(1+(7*y+9)/10) := by omega
  calc
    _ = (b^(J+230))^2 * ((2:ℕ)^((y+4)/5))^2 := by rw [← mul_pow, pow_add]; ac_rfl
    _ ≤ (2:ℕ)^y * ((2:ℕ)^((y+4)/5))^2 := Nat.mul_le_mul_right _ hb
    _ = (2:ℕ)^(y + 2*((y+4)/5)) := by rw [← pow_mul, mul_comm ((y+4)/5) 2, ← pow_add]
    _ ≤ (2:ℕ)^(2*(1+(7*y+9)/10)) := Nat.pow_le_pow_right (by decide) hy
    _ = _ := by rw [mul_comm 2 (1+(7*y+9)/10), pow_mul, pow_add, pow_one]

private theorem second {b J L c : ℕ} (hb : b^(4*J+460) ≤ 2^L) (hc : c^20 ≤ 2^L) :
    (b^J*c)^2*b^230 ≤ 2^L := by
  have hc' : c^4 ≤ 2^L := by
    by_cases hz : 0 < c
    · exact (Nat.pow_le_pow_right hz (by decide : 4 ≤ 20)).trans hc
    · have hzero : c = 0 := by omega
      simp [hzero]
  have hb' : (b^J * b^J * b^230)^2 ≤ 2^L := by
    rw [← pow_add, ← pow_add, ← pow_mul, show (J+J+230)*2 = 4*J+460 by omega]
    exact hb
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ = (b^J * b^J * b^230)^2 * c^4 := by ring
    _ ≤ (2:ℕ)^L * (2:ℕ)^L := Nat.mul_le_mul hb' hc'
    _ = _ := (pow_two _).symm

theorem eventual (J : ℕ) (hJ : 1 ≤ J) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ y, (PairTags.tags I P y).Nonempty →
      (b^J * 2^((y+4)/5) * b^230 ≤ 2 * 2^((7*y+9)/10)) ∧
        ∀ i : ↥I, (b^J*(MinorTrial.lowerSet I P i).card)^2 * b^230 ≤ 2^lo J b i.val := by
  filter_upwards [MinorBand.tags_lower J (2*(J+230)) hJ, MinorTrial.card_bound J,
    BandGrid.grows J (10*(4*J+460)+4)] with b htags hcard hg
  intro I P h y hy
  refine ⟨first (htags I P h y hy), fun i => ?_⟩
  exact second (BandSize.lower (K := J) (b := b) (C := 4*J+460) hg i.val).2 (hcard I P h i)

end BPSW.MinorNumbers

#check @BPSW.MinorNumbers.eventual
#print axioms BPSW.MinorNumbers.eventual
