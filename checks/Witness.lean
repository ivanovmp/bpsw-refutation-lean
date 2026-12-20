import BPSW.GramFinish

/- Independent audit. Reconstruct existence of the actual arithmetic witness,
   retaining more information than negation of universal correctness.
   No theorem named not_correct_ss, and no sparse-row equivalence, is used. -/

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 20000
open scoped BigOperators Classical
open Filter

namespace BPSW.Review1066

theorem primeMass : BoxClosure.PrimeMass := by
  have hs : MinorCase.Supply := by
    intro d
    obtain ⟨κ, hκ, hk, hc⟩ := MinorAccuracy.accuracy d
    have he := MinorNetwork.energy
      (MinorTwoForms.step (MinorRowsClosure.rows d) (GramFinish.gram d))
    exact ⟨κ, hκ, hk, MinorModel.freq d, hc, MinorModel.small d he⟩
  have hm := MinorMoment.estimate (MinorCase.bound hs)
  have ht := MinorTarget.bound (MinorFixed.need (by decide) hm)
  have ha := MinorGoal.minor ht ⟨4000, rfl⟩ (by decide)
  have hb := GramClosure.reduce (SignedGoal.reduce MomentClosure.slot ha)
  have hc := ArcClosure.reduce (ArcConclusion.reduce (SignalClosure.reduce hb))
  have hd := MarkClosure.reduce (TagClosure.reduce (PairClosure.reduce hc))
  have he := FreezeClosure.exchange (MarginClosure.reduce (StairClosure.reduce hd))
  exact MassClosure.prime_mass (SlotClosure.supply TerminalClosure.terminal he)

open SieveBridge SieveDyadic

/-- Intersect the eventual sieve requirements at one chosen v before
    asking for a package at the exceptional prime for that v. -/
theorem package :
    ∃ v j P : ℕ, 13 ≤ lo v ∧ Law.{0} v j P ∧ Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨c, hc, hp⟩ := primeMass
  obtain ⟨d₀, hd₀⟩ := BoxRate.small c hc
  have hn := NumberTests.numerical JointClosure.budget
  obtain ⟨d, ⟨K, hK⟩, hd⟩ := (hn.and_eventually (eventually_ge_atTop d₀)).exists
  obtain ⟨s₀, hs₀⟩ := hd₀ d hd K
  obtain ⟨s, ⟨params, hδ⟩, hm, hs⟩ :=
    (hK.and_eventually (hp.and (eventually_ge_atTop s₀))).exists
  have hs' : 100 ≤ s := by have := params.big; have := params.wide; omega
  obtain ⟨A, D, D₀, ε, hA, hD, hε, hw⟩ := hδ _ (BoxPrime.eta_pos hs' hc)
  obtain ⟨J, hJ, hmenu⟩ := CutoffMenu.exists_menu A D hε
  obtain ⟨t, hu⟩ := hw J hJ
  obtain ⟨menu, hmin, hrare⟩ := hmenu t
  obtain ⟨j, hj⟩ := hu menu hmin
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((SieveBridge.supply.{0} hD j).and (SieveBridgeCount.count.and (eventually_ge_atTop 13)))
  obtain ⟨m, hl, hr, ⟨v, hv, ⟨f⟩⟩, hmb⟩ :=
    (hm.and_eventually ((BoxPrime.eventual params hc (hs₀ s hs)).and
      (hj.and (eventually_ge_atTop M)))).exists
  obtain ⟨b⟩ := BoxClosure.input f (hr hl)
  obtain ⟨⟨P, hP, _, law⟩, ht, h13⟩ := hM v (hmb.trans hv)
  have he : 4 ≤ v^8 := (by omega : 4 ≤ v).trans
    (le_self_pow₀ (by omega : 1 ≤ v) (by decide : (8:ℕ) ≠ 0))
  exact ⟨v, j, P, (by decide : 13 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) he),
    law, CleanClosure.package b hA hD hJ hε.le hrare (by omega) ht P hP⟩

theorem assembly : Nonempty MasterAssembly.Assembly := by
  obtain ⟨v, j, P, hlo, law, ⟨p⟩⟩ := package
  letI := p.fi
  letI := p.fk
  letI := p.hd
  letI : Nonempty p.ι := p.D.nonempty.to_subtype.map Subtype.val
  letI : ∀ a, NeZero (SieveRough.R (primes v) p.z a) := SieveRough.nonzero _ _
  have ht (a : ℕ) (ha : a ∈ primes v) : 13 < a ∧ a ≤ hi v ∧ p.G.X < a := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
    exact ⟨hlo.trans_lt hl, hu, p.needs.hX.trans_lt hl⟩
  have hc : (primes v).card ≤ hi v :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  obtain ⟨U, hu, hf⟩ := SieveMixBuild.build p.C p.limits
    (fun a ha => ⟨(by decide : 1 < 13).trans (ht a ha).1, (ht a ha).2.1⟩) hc p.loss
  have hs := (law p.G p.s.A p.D.hd p.needs).trans
    (SieveSample.chance_ready p.s p.needs.disj p.two p.div p.needs.hz ht)
  obtain ⟨plan⟩ := HitPlan.plan p.s p.rates p.C U p.A p.M
    ⟨p.cover, p.pureRoom, hu, p.cutRoom, p.pureFee, hf, hs⟩
  obtain ⟨experiment⟩ := CutExperiment.experiment plan
  exact MasterExperiment.exists_assembly experiment

open NegFifteenFullNeighbours

theorem full : ∃ n : ℕ, FullNeighbourWitness n := by
  obtain ⟨a⟩ := assembly
  obtain ⟨A, B, t, d, Q, h⟩ := MasterAssembly.product_of_assembly a
  exact ⟨NegFifteenProduct.candidate A B, NegFifteenProduct.fullNeighbourWitness_of_product h⟩

/-- Pass from a congruence at each distinct prime to the same congruence
    at the full squarefree modulus. -/
theorem transfer {n : ℕ} (h : Squarefree n) (x : ℤ)
    (hx : ∀ p : ℕ, Nat.Prime p → p ∣ n → (x : ZMod p) = 0) :
    (x : ZMod n) = 0 := by
  rw [← Nat.prod_primeFactors_of_squarefree h]
  apply intCast_zero_of_distinct_primes
  · exact fun p hp => (Nat.mem_primeFactors.mp hp).1
  · exact fun p hp => hx p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

/-- The same minus sign occurs at the same exponent for all factors. -/
theorem mr {n : ℕ} (h : FullNeighbourWitness n) :
    (2 : ZMod n)^((n-1)/2) = -1 := by
  have h8 := h.residues.1
  have hz : (((2:ℤ)^((n-1)/2) - (-1) : ℤ) : ZMod n) = 0 := by
    apply transfer h.squarefree
    intro p hp hpn
    letI : Fact p.Prime := ⟨hp⟩
    have hp8 := (h.prime_residues p hp hpn).1
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have hχ : jacobiSym 2 p = -1 := by
      rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp ho]
      norm_num
    have he := legendreSym.eq_pow p 2
    rw [jacobiSym.legendreSym.to_jacobiSym, hχ] at he
    have he' : (2 : ZMod p)^(p/2) = -1 := by
      simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using he.symm
    obtain ⟨c, hc⟩ := h.predecessors p hp hpn
    have hk : (n-1)/4 = ((p-1)/4)*c := by
      apply Nat.mul_left_cancel (show 0 < 4 by decide)
      rw [← mul_assoc, show 4*((n-1)/4) = n-1 by omega, show 4*((p-1)/4) = p-1 by omega, hc]
    have hoc : Odd c := (Nat.odd_mul.mp (hk ▸ (Nat.odd_iff.mpr (by omega) : Odd ((n-1)/4)) :
      Odd (((p-1)/4)*c))).2
    have hk' : (n-1)/2 = (p/2)*c := by
      apply Nat.mul_left_cancel (show 0 < 2 by decide)
      rw [← mul_assoc, show 2*((n-1)/2) = n-1 by omega, show 2*(p/2) = p-1 by omega, hc]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
      sub_eq_zero, hk', pow_mul, he', hoc.neg_one_pow]
  simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
    sub_eq_zero] using hz

/-- The U branch holds at the odd part, using the scalar half-period
    directly instead of the valuation synchronization theorem. -/
theorem lucas {n : ℕ} (h : FullNeighbourWitness n) :
    lucasU (1 : ZMod n) 4 ((n+1)/2) = 0 := by
  have h8 := h.residues.1
  have hz : ((lucasU (1:ℤ) 4 ((n+1)/2) : ℤ) : ZMod n) = 0 := by
    apply transfer h.squarefree
    intro p hp hpn
    have hpRes := h.prime_residues p hp hpn
    have hp8 := hpRes.1
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have h2 := Nat.coprime_two_left.mpr ho
    have h4 : (4:ℤ).natAbs.Coprime p := by simpa using h2.pow_left 2
    have hu : IsUnit (2 : ZMod p) := by
      simpa using intCast_isUnit_of_coprime 2 p h2
    have hj : jacobiSym (1 - 4 * (4:ℤ)) p = -1 := by
      rw [show 1 - 4 * (4:ℤ) = selfridgeD 5 by decide]
      exact (selector_characters_of_residues hpRes).2
    have he := prime_lucasRatio_half_inert hp (by omega) 4 h4 hj
    let g := lucasRatio (1 : ZMod p) ((4 : ℤ) : ZMod p) (intCast_isUnit_of_coprime 4 p h4)
    have hg : g ^ ((p+1)/2) = 1 := by
      apply Units.ext
      simpa only [g, jacobiSym.at_four ho, Int.cast_one, map_one, Units.val_one,
        Units.val_pow_eq_pow_val] using he
    obtain ⟨c, hc⟩ := h.successors p hp hpn
    have hk : (n+1)/2 = ((p+1)/2)*c := by
      apply Nat.mul_left_cancel (show 0 < 2 by decide)
      rw [← mul_assoc, show 2*((n+1)/2) = n+1 by omega, show 2*((p+1)/2) = p+1 by omega, hc]
    rw [intCast_lucasU, Int.cast_one]
    apply (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hu (intCast_isUnit_of_coprime 4 p h4) _).mpr
    change g ^ ((n+1)/2) = 1
    rw [hk, pow_mul, hg, one_pow]
  simpa only [intCast_lucasU, Int.cast_one, Int.cast_ofNat] using hz

theorem witness :
    ∃ n a : ℕ, 1 < a ∧ a < n ∧ a ∣ n ∧ ¬ Nat.Prime n ∧
      Squarefree n ∧ 3 ≤ n ∧ Odd n ∧ (∀ z : ℕ, n ≠ z^2) ∧
      (∀ j < 5, jacobiSym (selfridgeD j) n = 1) ∧
      jacobiSym (selfridgeD 5) n = -1 ∧
      (∀ j ≤ 5, NoProperFactorAt n j) ∧ boundedFirstStop n = some 5 ∧
      selfridgeD 5 = -15 ∧ selfridgeQ 5 = 4 ∧ Nat.gcd 4 n = 1 ∧
      n-1 = 2^2*((n-1)/4) ∧ Odd ((n-1)/4) ∧
      (2 : ZMod n)^(2^1*((n-1)/4)) = -1 ∧
      n+1 = 2^1*((n+1)/2) ∧ Odd ((n+1)/2) ∧ lucasU (1 : ZMod n) 4 ((n+1)/2) = 0 ∧
      bpswWW n = true ∧ bpswSW n = true ∧ bpswWS n = true ∧ bpswSS n = true := by
  obtain ⟨n, h⟩ := full
  have h8 := h.residues.1
  have hg := inputGuards_of_residues h.residues
  obtain ⟨a, ha, ha', han⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ n) h.not_prime
  have hstop := (selected_iff_boundedFirstStop hg.1 hg.2.1 (by omega)).mp hg.2.2.2.1
  have hQ : selfridgeQ 5 = 4 := by decide
  have hcop : Nat.gcd 4 n = 1 := by
    have hc := hg.2.2.2.2
    rw [hQ] at hc
    exact hc
  have h1 : n-1 = 2^2*((n-1)/4) := by omega
  have h2 : Odd ((n-1)/4) := Nat.odd_iff.mpr (by omega)
  have h3 : (2 : ZMod n)^(2^1*((n-1)/4)) = -1 := by
    rw [show 2^1*((n-1)/4) = (n-1)/2 by omega]
    exact mr h
  have h4 : n+1 = 2^1*((n+1)/2) := by omega
  have h5 : Odd ((n+1)/2) := Nat.odd_iff.mpr (by omega)
  have h6 := lucas h
  have hs : AcceptsSS n := by
    refine Or.inr ⟨5, hg, ⟨2, _, h1, h2, Or.inr ⟨1, by decide, h3⟩⟩,
      ⟨1, _, h4, h5, Or.inl ?_⟩⟩
    simpa only [hQ, Int.cast_ofNat] using h6
  have hj := selector_characters_of_residues h.residues
  exact ⟨n, a, by omega, han, ha, h.not_prime, h.squarefree, hg.1, hg.2.1, hg.2.2.1,
    hj.1, hj.2, hg.2.2.2.1.2, hstop.1, by decide, hQ, hcop, h1, h2, h3, h4, h5, h6,
    (bpswWW_spec n).mpr (acceptsSS_implies_WW hs),
    (bpswSW_spec n).mpr (acceptsSS_implies_SW hs),
    (bpswWS_spec n).mpr (acceptsSS_implies_WS hs), (bpswSS_spec n).mpr hs⟩

end BPSW.Review1066

#check @BPSW.Review1066.full
#check @BPSW.Review1066.witness
#print axioms BPSW.Review1066.primeMass
#print axioms BPSW.Review1066.package
#print axioms BPSW.Review1066.assembly
#print axioms BPSW.Review1066.full
#print axioms BPSW.Review1066.transfer
#print axioms BPSW.Review1066.mr
#print axioms BPSW.Review1066.lucas
#print axioms BPSW.Review1066.witness
