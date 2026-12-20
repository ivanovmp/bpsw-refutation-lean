import BPSW.SieveBridge
import BPSW.SieveMixBuild

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.HitDesign BPSW.HitPaid BPSW.HitUniform BPSW.HitTorsion BPSW.HitJoint
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRough BPSW.SieveMixBuild
open BPSW.WordRange BPSW.TestSpectrum BPSW.CutSample

namespace BPSW.SieveClosure

structure Package (v j P : ℕ) where
  ι : Type
  κ : Type
  [fi : Fintype ι]
  [fk : Fintype κ]
  d : ℕ
  [hd : NeZero d]
  G : Pool ι d
  D : Paid G
  m : ℕ
  J : ℕ
  L : ℕ
  H : ℕ
  k : ℕ
  t : ℕ
  V : ℕ
  z : ℕ
  c : ℕ
  e : ℝ
  quota : ℝ
  u : ℝ
  s : Scale D (rep (primes v) z) (primes v) m J L H k t e quota u
  rates : Rates G u V
  C : Control V
  A : κ → Band (population G)
  M : HitPlan.Master D (R (primes v) z) (primes v) k t e quota
  cover : WordGap.covers A L H
  pureRoom : ∀ i, room C (A i)
  cutRoom : Room D u s.ζ M.del
  pureFee : (∑ i, Real.sqrt (cost (A i))) ≤ 1/100
  needs : Needs G v j P z s.E L (s.n+s.z) c
  two : ∀ p ∈ G.S, 2 ^ (p-1).factorization 2 ∣ s.E
  div : 60 ∣ s.A
  B : ℕ
  n : ℕ
  limits : Limits G m J (hi v) B z n
  loss : SieveMixBuild.price C d G.K L H m J G.s (hi v) B z n ≤ s.z

theorem finish {v j P : ℕ} (h : Law.{0} v j P) (hlo : 13 ≤ lo v) (p : Package v j P) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  letI := p.fi
  letI := p.fk
  letI := p.hd
  letI : Nonempty p.ι := p.D.nonempty.to_subtype.map Subtype.val
  letI : ∀ a, NeZero (R (primes v) p.z a) := nonzero _ _
  have ht (a : ℕ) (ha : a ∈ primes v) : 13 < a ∧ a ≤ hi v ∧ p.G.X < a := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
    exact ⟨hlo.trans_lt hl,hu,p.needs.hX.trans_lt hl⟩
  have hc : (primes v).card ≤ hi v :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  obtain ⟨U,hu,hf⟩ := SieveMixBuild.build p.C p.limits
    (fun a ha => ⟨(by decide : 1 < 13).trans (ht a ha).1,(ht a ha).2.1⟩) hc p.loss
  have hs := (h p.G p.s.A p.D.hd p.needs).trans
    (SieveSample.chance_ready p.s p.needs.disj p.two p.div p.needs.hz ht)
  exact HitPlan.not_correct_ss p.s p.rates p.C U p.A p.M
    ⟨p.cover,p.pureRoom,hu,p.cutRoom,p.pureFee,hf,hs⟩

theorem not_correct_ss {D j : ℕ} (hD : 16 ≤ D)
    (h : ∃ᶠ v : ℕ in atTop, ∀ P : ℕ, (P = 1 ∨ P.Prime ∧ D < P) → P ≤ cut v →
      Nonempty (Package v j P)) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  obtain ⟨v,hv,hs,hh⟩ := (h.and_eventually ((SieveBridge.supply.{0} hD j).and
    (eventually_ge_atTop 13))).exists
  obtain ⟨P,hP,hp,hl⟩ := hs
  obtain ⟨p⟩ := hv P hP hp
  have he : 4 ≤ v^8 := (by omega : 4 ≤ v).trans
    (le_self_pow₀ (by omega : 1 ≤ v) (by decide : (8:ℕ) ≠ 0))
  exact finish hl ((by decide : 13 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) he)) p

end BPSW.SieveClosure

#check @BPSW.SieveClosure.finish
#check @BPSW.SieveClosure.not_correct_ss
#print axioms BPSW.SieveClosure.finish
#print axioms BPSW.SieveClosure.not_correct_ss
