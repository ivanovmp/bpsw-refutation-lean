import BPSW.CutSample
import BPSW.MixInput

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterExperiment BPSW.MasterAssembly BPSW.MasterAverage
open BPSW.CutSample BPSW.MixSuccess BPSW.WordLabels

namespace BPSW.CutExperiment

variable {ι β κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {M : Finset β} {d : ℕ} [NeZero d] {l : Labels M} {P : Population ι l d}
    {T : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H : ℕ}

/-- Two independent thinnings are used to average over the master.
All probabilities below the master level refer to the joint draw,
including the private point coins. -/
structure Plan (U : Input P r T m J) (A : κ → Band P) (L H : ℕ) where
  F : Finset ℕ
  nonempty : F.Nonempty
  primes : Primes F
  disj : Disjoint F l.S
  size : ∀ i ∈ F, i ≤ P.X
  p : ℕ → ℝ
  q : ℕ → ℝ
  factor : ∀ i, P.p (l.tag i) = p i * q i
  rate : ℝ
  hrate : 0 ≤ rate
  hrate1 : rate ≤ 1
  bounds : ∀ i ∈ l.S, 0 ≤ p i ∧ p i ≤ 1
  thin : ∀ i ∈ l.S, 0 ≤ q i ∧ q i ≤ rate
  θ : ℝ
  hθ : 0 ≤ θ
  a : ℕ
  ha : 1 ≤ a
  hp : ∀ i ∈ l.S, p i * (i : ℝ) ≤ a
  hw : 2 ≤ P.w
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : P.X ^ j ≤ P.w ^ u
  diag : P.X ^ K * j ^ j ≤ (Fintype.card ↥F) ^ j
  Z : ℕ
  hZ : 0 < Z
  t : ℕ
  B : ℕ
  h : ℕ
  s : ℕ
  Y : ℕ
  hR : ∀ b, R b ≤ Y
  gap : Z * ((d * 1 * Y ^ s) * (2 ^ (2 * j) * (1 + 2 ^ u * a ^ K))) < t ^ (h*s)
  g : ℕ
  N : ℕ
  k : ℕ
  step : ℕ
  e : ℝ
  quota : ℝ
  hq : 0 ≤ quota
  hB : 0 < B
  hD : P.k ≤ B
  hbin : (∑ i ∈ Finset.range (P.k + 1), B.choose i) < g
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F
  lower : (T.card : ℝ) * rate ^ step * ((N - 1 : ℕ) : ℝ) <
    (θ - ((h*s : ℕ) : ℝ) * rate / ((k + 1 : ℕ) : ℝ)) * quota
  need : B ^ h * g ≤ (B - P.k) ^ h * N
  base : Finset β → Prop
  cover : WordGap.covers A L H
  fits : ∀ a ∈ M.powerset, base a → ∀ j, WordRange.fits (A j) a
  mass : θ + (∑ i ∈ l.S, p i) / ((K : ℝ)+1) + 1 / Z ≤
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) -
      (∑ j ∈ Finset.Ioc m J, fee U j)
  supply : ∀ a ∈ M.powerset, base a → ∀ X : Finset ℕ,
    X.card < h*s → (X ∩ high l a).card ≤ k →
    ∃ c : Cut P a, Nonempty (Old U F X c L H step t e quota)

variable {U : Input P r T m J} {A : κ → Band P} (G : Plan U A L H)

def event (sel : Finset ℕ) : Prop :=
  ∃ a ∈ M.powerset, G.base a ∧ both U L H a ∧ high l a = sel

theorem success :
    G.θ + (∑ i ∈ l.S, G.p i) / ((G.K : ℝ)+1) + 1 / G.Z ≤
      chance l.S (fun i => G.p i * G.q i) (event G) := by
  have he := MixSuccess.project U G.cover G.base G.fits (event G)
    (fun a ha hb hh => ⟨a,ha,hb,hh,rfl⟩)
  rw [show (fun i => P.p (l.tag i)) = (fun i => G.p i * G.q i) from funext G.factor] at he
  exact G.mass.trans he

omit [Nonempty ι] in
theorem interpret (S : Finset ℕ) (hS : S ⊆ l.S)
    (he : G.θ ≤ chance S G.q (event G)) :
    ∃ b : ℕ → (ZMod (modulus S))ˣ,
      (∀ i ∈ G.F, (b i : ZMod (modulus S)) = i) ∧
      Nonempty (Draw G.F (modulus S) b G.t (G.h*G.s) (d * 1 * G.Y ^ G.s) d R) := by
  have hp : Primes S := fun p h => l.prime p (hS h)
  have hc (i) (hi : i ∈ G.F) : i.Coprime (modulus S) :=
    MasterLaw.coprime_product hp (G.primes i hi)
      (fun hh => Finset.disjoint_left.mp G.disj hi (hS hh))
  let b (i : ℕ) := if hi : i ∈ G.F then ZMod.unitOfCoprime i (hc i hi) else 1
  have hb (i) (hi : i ∈ G.F) : (b i : ZMod (modulus S)) = i := by
    rw [show b i = ZMod.unitOfCoprime i (hc i hi) from dif_pos hi,ZMod.coe_unitOfCoprime]
  refine ⟨b,hb,?_⟩
  letI : NeZero (modulus ∅) := ⟨by simp [modulus]⟩
  rw [show (1:ℕ) = modulus ∅ by simp [modulus]]
  refine MasterDraw.of_event hp b P.v emptyUnit r T (event G) G.q
    G.hR G.hB G.hD G.hbin G.hsmall G.hrate G.hrate1 G.hq
    (fun i hi => G.thin i (hS hi)) he G.lower G.need ?_
  intro sel hsel hs X hX hi
  obtain ⟨a,ha,hh,hg,rfl⟩ := hs
  obtain ⟨c,⟨o⟩⟩ := G.supply a ha hh X hX hi
  exact ready_of_old hp b hb o hg hsel

include G in
theorem experiment : Nonempty Experiment := by
  refine ⟨{
    F := G.F
    nonempty := G.nonempty
    labels := l.S
    primes := G.primes
    high := l.prime
    disj := G.disj
    p := G.p
    q := G.q
    event := event G
    θ := G.θ
    a := G.a
    X := P.X
    z := P.w
    k := G.K
    j := G.j
    L := G.u
    cost := d * 1 * G.Y ^ G.s
    M := G.Z
    t := G.t
    n := G.h*G.s
    hθ := G.hθ
    hM := G.hZ
    bounds := G.bounds
    thinBounds := fun i hi => ⟨(G.thin i hi).1,(G.thin i hi).2.trans G.hrate1⟩
    size := G.size
    hX := Nat.zero_lt_of_lt P.hX
    hz := G.hw
    hpow := G.hpow
    ha := G.ha
    hp := fun i hi => ⟨(P.hs i hi).1,(P.hs i hi).2,G.hp i hi⟩
    diag := G.diag
    gap := G.gap
    success := success G
    interpret := ?_ }⟩
  intro S hs _ he
  obtain ⟨b,hb,h⟩ := interpret G S hs he
  exact ⟨b,d,inferInstance,R,inferInstance,hb,h⟩

include G in
theorem not_correct_ss : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  obtain ⟨m'⟩ := experiment G
  obtain ⟨g⟩ := exists_assembly m'
  exact not_correct_ss_of_assembly g

end BPSW.CutExperiment

#check @BPSW.CutExperiment.success
#check @BPSW.CutExperiment.interpret
#check @BPSW.CutExperiment.experiment
#check @BPSW.CutExperiment.not_correct_ss
#print axioms BPSW.CutExperiment.success
#print axioms BPSW.CutExperiment.interpret
#print axioms BPSW.CutExperiment.experiment
#print axioms BPSW.CutExperiment.not_correct_ss
