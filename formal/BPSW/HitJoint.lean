import BPSW.HitUniform
import BPSW.HitTorsion
import BPSW.PairMoment
import BPSW.HitExponent

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitUniform BPSW.HitCoins
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess BPSW.CutSample
open BPSW.HitTorsion BPSW.MasterAverage BPSW.HitPool BPSW.HitCharge

namespace BPSW.HitJoint

variable {ι κ : Type*} [Fintype ι] {d : ℕ} {G : Pool ι d}
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {D : Paid G} {T : Finset ℕ} {m J L H k t V : ℕ} {e quota u : ℝ}

structure Rates (G : Pool ι d) (u : ℝ) (V : ℕ) where
  α : ℝ
  η : ℝ
  t : ℝ
  ha : 0 < α
  hη : 0 ≤ η
  hη' : η ≤ 1
  hp : ∀ r ∈ G.S, α * links G.I G.w r ≤ G.p r
  hl : ∀ i ∈ G.I, ∀ r ∈ G.w i, 1 / G.p r ≤ η * r
  he : 0 ≤ u
  ht : 0 < t
  hs : t ≤ u^2
  hd : t ≤ u * (G.degree + 1 : ℝ)
  hV : 1 < V
  pair : PairMoment.cost G.S G.p / Real.log V ≤ 1/100
  count : (∑ i ∈ G.S, G.p i) / (G.K + 1 : ℝ) ≤ 1/4
  risk : 2 * budget G.I G.w G.D G.ρ α η / t ≤ 1/5

def base (G : Pool ι d) (u : ℝ) (V : ℕ) (E : Finset ℕ → Prop) :=
  HitBase.event (population G) G.I u (fun S => E S ∧ PairTorsion.pairs S ≤ V)

theorem mass (b : Rates G u V) (E : Finset ℕ → Prop)
    (h : 99/100 ≤ chance G.S G.p E) :
    53/100 ≤ chance (bits G.S G.I) (population G).p (base G u V E) := by
  have hh := PairMoment.restrict G.S G.p E (fun r hr => (G.highPrime r hr).one_lt)
    G.prob V b.hV
  refine le_trans ?_ (HitDesign.lower G (fun S => E S ∧ PairTorsion.pairs S ≤ V)
    b.ha b.hη b.hη' b.hp b.hl b.he b.ht b.hs b.hd)
  linarith only [hh,h,b.pair,b.count,b.risk]

variable [NeZero d] (s : Scale D r T m J L H k t e quota u)

/-- The only event still required from outside the joint draw is
arithmetic and depends on the selected high labels alone. -/
def ready (S : Finset ℕ) : Prop :=
  S.card ≤ G.K → ∀ Q ⊆ S, ∀ hQ : Primes Q, Prepared s Q hQ

theorem supply (C : Control V) (U : Input (population G) r T m J)
    {k' : ℕ} (hroom : Room D u s.ζ k') (hl : price C U L H ≤ s.z)
    {a : Finset (ℕ ⊕ ι)} (h : base G u V (ready s) a)
    (X : Finset ℕ) (hx : (X ∩ high (setup G.highPrime G.I) a).card ≤ k') :
    ∃ c : Cut (population G) a,
      Nonempty (Old U (D.F.image G.b) X c L H k t e quota) := by
  obtain ⟨c,hr⟩ := retain D h hx s.hz hroom
  exact ⟨c,HitUniform.old s U c hr (h.1.1.1 h.1.2 c.T c.subT c.hT)
    ((loss_le C U c L H h.1.2 h.1.1.2).trans hl)⟩

omit [∀ b, NeZero (R b)] [NeZero d] in
theorem ready_of (S : Finset ℕ) (ha : ∀ i ∈ S, 2 ^ (i-1).factorization 2 ∣ s.A)
    (hl : S.card ≤ G.K → ∀ Q ⊆ S, ∀ hQ : Primes Q,
      HitSieve.Lists (full G) T G.v R D.target s.E s.A L (s.n+s.z) Q hQ) :
    ready s S := by
  intro hc Q hq hQ
  exact ⟨HitExponent.label Q hQ s.A s.bounds.hA (fun i hi => ha i (hq hi)), hl hc Q hq hQ⟩

end BPSW.HitJoint

#check @BPSW.HitJoint.mass
#check @BPSW.HitJoint.supply
#check @BPSW.HitJoint.ready_of
#print axioms BPSW.HitJoint.mass
#print axioms BPSW.HitJoint.supply
#print axioms BPSW.HitJoint.ready_of
