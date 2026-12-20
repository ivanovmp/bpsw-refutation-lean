import BPSW.TwistReady
import BPSW.TwistBoth
import BPSW.TwistPole
import BPSW.StairExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistTarget


open DirichletCharacter Filter BPSW.TwistPrice BPSW.BoxDyadic

noncomputable def height (b : ℕ) : ℝ := 2*((2:ℝ)^b)^2

def Wide : Prop := ∀ D : ℕ, 1 ≤ D → ∀ᶠ b : ℕ in atTop,
  TwistZero.All (b^64) (radius D b) ((b:ℝ)^2) (height b)

noncomputable def Strip (D b : ℕ) := {z : ℂ | |z.re-1| ≤ 2*width D b ∧ |z.im| ≤ height b}

def Control (D b : ℕ) : Prop := ∀ z ∈ Strip D b,
  (TwistRegular.G z ≠ 0 ∧ ‖logDeriv TwistRegular.G z‖ ≤ (b:ℝ)^3 ∧
    ‖TwistRegular.Z z‖ ≤ (b:ℝ)^3) ∧
  ∀ (q : ℕ) [NeZero q], q ≤ b^64 → ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → χ ≠ 1 → LFunction χ z ≠ 0 ∧ ‖LFunction χ z‖ ≤ (b:ℝ)^2 ∧
      ‖logDeriv (LFunction χ) z‖ ≤ 2*(b:ℝ)

def Band : Prop := ∀ s D : ℕ, 100 ≤ s → 1 ≤ D → ∀ᶠ m : ℕ in atTop,
  PageRoot.Good s m → Control D (bits s m)

theorem band (h : Wide) : Band := by
  intro s D hs hD
  obtain ⟨ε,hε,hr⟩ := TwistPole.radius
  obtain ⟨η,C,hη,_,hc⟩ := TwistRegular.radius
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have ht := StairExchange.grows hs
  filter_upwards [ht.eventually (TwistReady.eventual hD (lt_min hε hη)),
    ht.eventually (h D hD),ht.eventually (eventually_ge_atTop n),PageWidth.eventual hs]
    with m hp hg hC hw
  intro hgood z hz
  let b := bits s m
  obtain ⟨hb,hl,hr',he,p⟩ := hp
  have hfree := TwistReady.free hD hgood hb hl hr' hw
  obtain ⟨hε',hη'⟩ := le_min_iff.mp he
  have hh : |z.re-1| ≤ 2*(scale D b/2000) := by
    rw [TwistPrice.scale,mul_div_cancel_left₀ _ (by norm_num : (2000:ℝ) ≠ 0)]
    exact hz.1
  obtain ⟨_,_,hi,hd,_⟩ := size hD hb hl
  constructor
  · have hu : 1 ≤ b^64 := by
      have : 0 < b := by omega
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨hnz,hlog,hz'⟩ := TwistBoth.zeta p hg hr hε' hfree hu hc hη' hh hz.2
    have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hcr : C ≤ (b:ℝ) := hn.le.trans (Nat.cast_le.mpr hC)
    have h₀ : (b:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    have h₁ : 2*(b:ℝ)^2 ≤ (b:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hbr (sq_nonneg (b:ℝ))]
    have h₂ : 2*(b:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    exact ⟨hnz,hlog.trans (max_le (by linarith) (by linarith)),hz'.trans
      (max_le (by linarith) (by linarith))⟩
  intro q hq hq' χ hχ hn'
  obtain ⟨h₁,h₂,h₃⟩ := TwistStrip.bound p hg hr hε' hfree hq' hχ hh hz.2 (Or.inl hn')
  exact ⟨h₁,h₂,h₃.trans hd⟩

end BPSW.TwistTarget

#check @BPSW.TwistTarget.band
#print axioms BPSW.TwistTarget.band
