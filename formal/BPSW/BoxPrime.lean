import BPSW.BoxPlace
import BPSW.BoxDensity
import BPSW.BoxRate

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxDyadic BPSW.BoxPlace BPSW.BoxDensity

namespace BPSW.BoxPrime

noncomputable def mass (s m : ℕ) := BoxWeight.mass (choices s m) (2*s)
noncomputable def sum (s m : ℕ) :=
  ∑ p ∈ primes (X s m), BoxWeight.weight (choices s m) (2*s) (p-1)

def Lower (c : ℝ) (s m : ℕ) :=
  c * X s m * mass s m ≤ sum s m * bits s m

noncomputable def mu (s : ℕ) := BoxMass.lower (2*s) (12*s-3)
noncomputable def eta (c : ℝ) (s : ℕ) := density c (mu s) (4*s) (2*s)

variable {s d K m : ℕ} {c : ℝ}

theorem mu_pos (hs : 100 ≤ s) : 0 < mu s :=
  BoxMass.positive (by omega : 0 < 12*s-3)

theorem eta_pos (hs : 100 ≤ s) (hc : 0 < c) : 0 < eta c s := by
  have hh := mu_pos hs
  have ht : 0 < s := by omega
  unfold eta density
  positivity

theorem eventual (p : Parameters s d) (hc : 0 < c)
    (hr : 2 * Real.exp 7 * BoxRate.cost s d K ≤ c/4) :
    ∀ᶠ m : ℕ in atTop, Lower c s m → ∀ H : ℕ, X s m+1 ≤ H * T s m^K →
      ∃ r : CleanSupply.Raw (X s m+1) (T s m) (Z s d m) (B s m) H,
        eta c s * X s m/bits s m ≤ (r.I.card:ℝ) := by
  have hs : 100 ≤ s := by have := p.big; have := p.wide; omega
  have ht : 0 < s := by omega
  have hd : 0 < d := by have := p.big; omega
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  have hε : 0 < slack c K := by unfold slack; positivity
  have hw := BoxDecay.eventual (J := (↑(4*s:ℕ):ℝ)^(2*s)) (24*s*s) (by positivity)
    (mu_pos hs) hε
  filter_upwards [hw,eventually_ge_atTop T₀,eventually_ge_atTop (6*(2*s)),
    eventually_ge_atTop 1] with m he ht' hm' hm
  intro hlow H hk
  obtain ⟨_,_,hb,_,_,_,hx,hu,_,hl⟩ := widths p hm
  have hpos : 0 < bits s m := by omega
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := lengths p m
  have h5 := (scale p hm).2.2.2.2.2
  have hj : D s m * 2^m ≤ X s m := by
    rw [D,← pow_add]; exact Nat.pow_le_pow_right (by decide) hx
  have hn := (Nat.lt_two_pow_self (n := m)).le
  have ht0 : T₀ ≤ 2^left s m := (ht'.trans hn).trans (Nat.pow_le_pow_right (by decide) hl)
  have he' : 8^m * 2^left s m ≤ 2^right s m := by
    rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hu
  have hh : mu s ≤ mass s m :=
    hT _ m (12*s-3) (2*s) ht0 hm (by omega) he'
  have hu' := BoxRate.bound (K := K) ht hd hpos hb h0 h1 h3 h4 h2
  exact BoxDensity.supply (data p hm hk) (ready p hm hk (hm'.trans hn)) hpos
    (le_refl (2^(bits s m/d))) (Nat.pow_le_pow_right (by decide) h5)
    hj hc (mu_pos hs) hh he.1 he.2
    ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans hr) hlow

end BPSW.BoxPrime

#check @BPSW.BoxPrime.mu_pos
#check @BPSW.BoxPrime.eta_pos
#check @BPSW.BoxPrime.eventual
#print axioms BPSW.BoxPrime.mu_pos
#print axioms BPSW.BoxPrime.eta_pos
#print axioms BPSW.BoxPrime.eventual
