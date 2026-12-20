import BPSW.MassData
import BPSW.MassCost

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassBox BPSW.MassData BPSW.MassCriterion

namespace BPSW.MassReady


variable {s r p : ℕ}

theorem ready (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p) :
    ∀ᶠ m : ℕ in atTop, Ready s m (N s m) (hi p (m/step r p)) (lo p (m/step r p)) (capValue s) := by
  let w := step r p
  have hp := c.pos
  have hw : 0 < w := by unfold w step; positivity
  have hM : 0 ≤ capValue s := by unfold capValue; positivity
  have hμ : 0 < BoxPrime.mu s / 23040 := div_pos (BoxPrime.mu_pos hs) (by norm_num)
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  obtain ⟨U,hU⟩ := eventually_atTop.1 (MassCost.eventual (K s) w hM hμ)
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop 1,
    eventually_ge_atTop (17*w),eventually_ge_atTop (U*w)] with m hT' hm hu' hU'
  let u := m/w
  have hu : 17 ≤ u := (Nat.le_div_iff_mul_le hw).mpr hu'
  have hu₀ : U ≤ u := (Nat.le_div_iff_mul_le hw).mpr hU'
  have hh : w*u ≤ m := Nat.mul_div_le m w
  have he : m ≤ 2*w*u := by
    have hz : m < w*(u+1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self u)
    have hb : w ≤ w*u := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_add,mul_one] at hz
    rw [mul_assoc]
    omega
  have b : Facts s m u p r := MassData.bounds hs hp hu hh
  have hc : BoxPrime.mu s / 23040 ≤ center s m := by
    have ht : T₀ ≤ 2^left s m := (hT'.trans b.slots).trans (Nat.lt_two_pow_self.le)
    have hx : 8^m * 2^left s m ≤ 2^right s m := by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) b.width
    exact div_le_div_of_nonneg_right (hT _ m (12*s-3) (2*s) ht hm (by omega) hx) (by norm_num)
  obtain ⟨ha,hb⟩ := hU u hu₀ he (n := N s m) b.equal.symm
  obtain ⟨hd,hq⟩ := MassCost.costs b.pos b.exp b.order b.size ha hb hc hM hμ
  exact ⟨b.equal,b.pos,b.tmin,b.order,b.zmax,hM,MassData.cap b hm,hq,
    MassGap.gap b.tmin (j := u) rfl b.zmin b.fits c.even c.small b.pos
      (MassFee.main c (by omega : 1 ≤ u) he rfl b.equal.symm) hd⟩

def Signed (s r p m : ℕ) :=
  ∃ G : ℕ → ℝ, Smooth s m (N s m) (hi p (m/step r p)) (lo p (m/step r p)) G

theorem reduction (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (h : ∃ᶠ m : ℕ in atTop, Signed s r p m) :
    ∃ᶠ m : ℕ in atTop, BoxPrime.Lower (1/368640) s m := by
  apply (h.and_eventually ((ready hs c).and (MassCriterion.eventual s))).mono
  rintro m ⟨⟨G,hG⟩,h1,h2⟩
  exact h2 (by omega) h1 hG

end BPSW.MassReady

#check @BPSW.MassReady.ready
#check @BPSW.MassReady.reduction
#print axioms BPSW.MassReady.ready
#print axioms BPSW.MassReady.reduction
