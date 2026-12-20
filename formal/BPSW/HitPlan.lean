import BPSW.HitJoint

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitUniform BPSW.HitCoins
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess BPSW.CutSample
open BPSW.HitTorsion BPSW.MasterAverage BPSW.HitJoint BPSW.CutExperiment

namespace BPSW.HitPlan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ} [NeZero d] {G : Pool ι d}
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {D : Paid G} {T : Finset ℕ} {m J L H k t V : ℕ} {e quota u : ℝ}

structure Master (D : Paid G) (R : ℕ → ℕ) (T : Finset ℕ) (k t : ℕ) (e quota : ℝ) where
  rate : ℝ
  pos : 0 < rate
  le : rate ≤ 1
  thin : ∀ i ∈ G.S, G.p i ≤ rate
  a : ℕ
  ha : 1 ≤ a
  hp : ∀ i ∈ G.S, G.p i / rate * (i : ℝ) ≤ a
  hw : 2 ≤ G.z
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : G.X ^ j ≤ G.z ^ u
  diag : G.X ^ K * j ^ j ≤ D.F.card ^ j
  B : ℕ
  h : ℕ
  s : ℕ
  Y : ℕ
  hR : ∀ b, R b ≤ Y
  gap : 12 * ((d * 1 * Y ^ s) * (2 ^ (2 * j) * (1 + 2 ^ u * a ^ K))) < t ^ (h*s)
  g : ℕ
  N : ℕ
  del : ℕ
  hq : 0 ≤ quota
  hB : 0 < B
  hD : G.K ≤ B
  hbin : (∑ i ∈ Finset.range (G.K + 1), B.choose i) < g
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ D.F.card
  lower : (T.card : ℝ) * rate ^ k * ((N - 1 : ℕ) : ℝ) <
    (1/10 - ((h*s : ℕ) : ℝ) * rate / ((del + 1 : ℕ) : ℝ)) * quota
  need : B ^ h * g ≤ (B - G.K) ^ h * N
  count : (∑ i ∈ G.S, G.p i / rate) / ((K : ℝ)+1) ≤ 1/4

variable (s : Scale D r T m J L H k t e quota u) (b : Rates G u V)
    (C : Control V) (U : Input (population G) r T m J)
    (A : κ → Band (population G)) (M : Master D R T k t e quota)

structure Tests (s : Scale D r T m J L H k t e quota u) (C : Control V)
    (U : Input (population G) r T m J) (A : κ → Band (population G))
    (M : Master D R T k t e quota) : Prop where
  cover : WordGap.covers A L H
  pureRoom : ∀ i, room C (A i)
  mixedLoss : price C U L H ≤ s.z
  cutRoom : Room D u s.ζ M.del
  pureFee : (∑ i, Real.sqrt (cost (A i))) ≤ 1/100
  mixedFee : (∑ j ∈ Finset.Ioc m J, fee U j) ≤ 1/100
  sieve : 99/100 ≤ chance G.S G.p (ready s)

include b in
theorem plan (h : Tests s C U A M) : Nonempty (Plan U A L H) := by
  have hf : Fintype.card ↥(D.F.image G.b) = D.F.card := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ G.inj]
  refine ⟨{
    F := D.F.image G.b
    nonempty := D.nonempty.image _
    primes := ?_
    disj := ?_
    size := ?_
    p := fun i => G.p i / M.rate
    q := fun _ => M.rate
    factor := fun i => (div_mul_cancel₀ (G.p i) M.pos.ne').symm
    rate := M.rate
    hrate := M.pos.le
    hrate1 := M.le
    bounds := fun i hi => ⟨div_nonneg (G.prob i hi).1 M.pos.le,
      (div_le_one M.pos).mpr (M.thin i hi)⟩
    thin := fun _ _ => ⟨M.pos.le,le_rfl⟩
    θ := 1/10
    hθ := by norm_num
    a := M.a
    ha := M.ha
    hp := M.hp
    hw := M.hw
    K := M.K
    j := M.j
    u := M.u
    hpow := M.hpow
    diag := by rw [hf]; exact M.diag
    Z := 12
    hZ := by decide
    t := t
    B := M.B
    h := M.h
    s := M.s
    Y := M.Y
    hR := M.hR
    gap := M.gap
    g := M.g
    N := M.N
    k := M.del
    step := k
    e := e
    quota := quota
    hq := M.hq
    hB := M.hB
    hD := M.hD
    hbin := M.hbin
    hsmall := by rw [hf]; exact M.hsmall
    lower := M.lower
    need := M.need
    base := base G u V (ready s)
    cover := h.cover
    fits := fun _ _ hb i => fits_of C (A i) hb.1.2 hb.1.1.2 (h.pureRoom i)
    mass := ?_
    supply := fun _ _ ha X _ hx => HitJoint.supply s C U h.cutRoom h.mixedLoss ha X hx }⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.prime i
  · apply Finset.disjoint_left.mpr
    intro j hj hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.disj _ hr i rfl
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.hx i
  · change 1/10 + (∑ i ∈ G.S, G.p i / M.rate) / ((M.K : ℝ)+1) + 1 / (↑(12:ℕ) : ℝ) ≤
      chance (bits G.S G.I) (population G).p (base G u V (ready s)) -
        (∑ i, Real.sqrt (cost (A i))) - (∑ j ∈ Finset.Ioc m J, fee U j)
    linarith only [HitJoint.mass b _ h.sieve,M.count,h.pureFee,h.mixedFee]

include b in
theorem not_correct_ss (h : Tests s C U A M) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  haveI : Nonempty ι := D.nonempty.to_subtype.map Subtype.val
  obtain ⟨g⟩ := plan s b C U A M h
  exact CutExperiment.not_correct_ss g

end BPSW.HitPlan

#check @BPSW.HitPlan.plan
#check @BPSW.HitPlan.not_correct_ss
#print axioms BPSW.HitPlan.plan
#print axioms BPSW.HitPlan.not_correct_ss
