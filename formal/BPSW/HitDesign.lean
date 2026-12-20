import BPSW.HitCharge
import BPSW.HitBase

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.TestSpectrum Real BPSW.MasterCrt BPSW.HitCoins BPSW.HitPool BPSW.HitCharge
open BPSW.WordRange BPSW.MasterAverage BPSW.WordLabels

namespace BPSW.HitDesign

structure Pool (ι : Type*) [Fintype ι] (d : ℕ) where
  b : ι → ℕ
  inj : Function.Injective b
  prime : ∀ i, (b i).Prime
  v : ℕ → (ZMod d)ˣ
  S : Finset ℕ
  highPrime : Primes S
  disj : ∀ r ∈ S, ∀ i, r ≠ b i
  I : Finset ι
  w : ι → Finset ℕ
  sub : ∀ i ∈ I, w i ⊆ S
  D : ℕ
  width : ∀ i, (w i).card ≤ D
  p : ℕ → ℝ
  prob : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1
  small : ∀ r ∈ S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ)
  X : ℕ
  z : ℕ
  hz : 0 < z
  hX : 1 < X
  hx : ∀ i, b i ≤ X
  hs : ∀ r ∈ S, z ≤ r ∧ r ≤ X
  pop : 93 * log X ≤ 100 * log (Fintype.card ι)
  ρ : ℝ
  R : ℝ
  η : ℝ
  hR : 0 < R
  hρ : 0 < ρ
  rate : ρ * Fintype.card ι ≤ 8 * R
  hη : 0 ≤ η
  hi : ∀ r ∈ S, p r ≤ η
  feasible : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ

variable {ι : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)

private theorem tag_bound {β : Type*} {M : Finset β} (l : Labels M)
    (p : β → ℝ) (η : ℝ) (h : ∀ r ∈ l.S, p (l.tag r) ≤ η) :
    ∀ i ∈ l.S.image l.tag, p i ≤ η := by
  intro i hi
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
  exact h r hr

noncomputable def population : Population ι (setup G.highPrime G.I) d where
  b := G.b
  inj := G.inj
  prime := G.prime
  v := G.v
  u r i := if h : r ∈ G.S then ZMod.unitOfCoprime (G.b i)
    ((Nat.coprime_primes (G.prime i) (G.highPrime r h)).mpr (G.disj r h i).symm) else 1
  unit := by
    intro r hr i
    change r ∈ G.S at hr
    simp only [dif_pos hr,ZMod.coe_unitOfCoprime]
  labels := labels G.w
  p := prob G.w G.p G.ρ
  prob := prob_bounds G.S G.I G.w G.p G.hρ G.prob G.feasible
  small := small G.highPrime G.I G.w G.p G.hρ G.small G.feasible
  X := G.X
  w := G.z
  hw := G.hz
  hX := G.hX
  hx := G.hx
  hs := G.hs
  pop := G.pop
  ρ := G.ρ
  R := G.R
  η := G.η
  hR := G.hR
  hρ := G.hρ.le
  rate := G.rate
  hη := G.hη
  hi := tag_bound (setup G.highPrime G.I) (prob G.w G.p G.ρ) G.η G.hi
  k := G.K
  D := G.degree
  width := G.D + 1
  hwid := fun i => width G.w i (G.width i)
  s := G.s
  m := G.m
  qmax := G.qmax

theorem marg (i : ι) (hi : i ∈ G.I) :
    (∏ r ∈ (population G).labels i, (population G).p r) = (population G).ρ :=
  marginal G.w G.p i G.hρ (G.feasible i hi)


theorem lower (other : Finset ℕ → Prop) {α η e t : ℝ} (ha : 0 < α) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hp : ∀ r ∈ G.S, α * links G.I G.w r ≤ G.p r)
    (hl : ∀ i ∈ G.I, ∀ r ∈ G.w i, 1 / G.p r ≤ η * r)
    (he : 0 ≤ e) (ht : 0 < t) (hs : t ≤ e^2) (hd : t ≤ e * (G.degree + 1 : ℝ)) :
    chance G.S G.p other - (∑ i ∈ G.S, G.p i) / (G.K + 1 : ℝ) -
      2 * budget G.I G.w G.D G.ρ α η / t ≤
      chance (bits G.S G.I) (population G).p (HitBase.event (population G) G.I e other) := by
  have hh := HitCharge.charge G.S G.I G.w G.p G.sub (fun i _ => G.width i)
    G.hρ ha hη hη' hp hl G.feasible
  refine le_trans ?_ (HitBase.mass (population G) G.I other
    (fun i hi => HitCoins.subset G.S G.I G.w i hi (G.sub i hi)) (marg G) he ht hs hd)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) ht.le)

end BPSW.HitDesign

#check @BPSW.HitDesign.marg
#check @BPSW.HitDesign.lower
#print axioms BPSW.HitDesign.marg
#print axioms BPSW.HitDesign.lower
