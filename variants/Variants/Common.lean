import BPSW.Resolution

/-!
Shared definitions, algebraic identities, prime completeness, and unbounded
witness extraction for all six formally refuted BPSW variants:
  1. WW (weak Fermat base-2 + ordinary Lucas, Selfridge Method A)
  2. SW (strong Miller-Rabin base-2 + ordinary Lucas, Method A)
  3. WS (weak Fermat base-2 + strong Lucas, Method A)
  4. SS (strong Miller-Rabin base-2 + strong Lucas, Method A, 1980)
  5. SS with Selfridge Method A* (P = 5, Q = 5 when D = 5)
  6. Enhanced BPSW (Baillie-Fiori-Wagstaff 2021: Method A*, strong MR2,
     strong Lucas, Lucas-V congruence V_{n+1} = 2Q, and Euler-Jacobi
     congruence Q^{(n+1)/2} = Q * (Q/n) mod n).
-/

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 20000
open scoped BigOperators Classical

namespace BPSW.Variants

open Filter SieveBridge SieveDyadic NegFifteenProduct NegFifteenFullNeighbours

/-! ### 1. Method A* parameters and Enhanced BPSW (2021) components -/

/-- Selfridge Method A* parameter P: replaces (1, -1) by (5, 5) when D = 5 (k = 0). -/
def methodAStarP (k : ℕ) : ℤ := if k = 0 then 5 else 1

/-- Selfridge Method A* parameter Q: replaces (1, -1) by (5, 5) when D = 5 (k = 0). -/
def methodAStarQ (k : ℕ) : ℤ := if k = 0 then 5 else selfridgeQ k

/-- Method A* preserves the exact discriminant P^2 - 4Q = D_k at every index. -/
theorem methodAStar_discriminant (k : ℕ) :
    methodAStarP k ^ 2 - 4 * methodAStarQ k = selfridgeD k := by
  cases k with
  | zero => decide
  | succ k =>
      simpa [methodAStarP, methodAStarQ] using selfridge_discriminant (k + 1)

/-- Input guards for Method A*, checking gcd(|Q*|, n) = 1. -/
def InputGuardsAStar (n k : ℕ) : Prop :=
  3 ≤ n ∧ Odd n ∧ (∀ a : ℕ, n ≠ a ^ 2) ∧ Selected n k ∧
    (methodAStarQ k).natAbs.gcd n = 1

/-- Extra Lucas-V congruence from Baillie-Fiori-Wagstaff (2021). -/
def LucasV2Q (n : ℕ) (P Q : ZMod n) : Prop :=
  lucasV P Q (n + 1) = 2 * Q

/-- Extra Euler-Jacobi congruence for Q from Baillie-Fiori-Wagstaff (2021). -/
def EulerJacobiQ (n : ℕ) (Q : ℤ) : Prop :=
  (Q : ZMod n) ^ ((n + 1) / 2) = (Q : ZMod n) * (jacobiSym Q n : ZMod n)

def lucasV2QBool (n : ℕ) (P Q : ZMod n) : Bool :=
  decide (lucasV P Q (n + 1) = 2 * Q)

def eulerJacobiQBool (n : ℕ) (Q : ℤ) : Bool :=
  decide ((Q : ZMod n) ^ ((n + 1) / 2) = (Q : ZMod n) * (jacobiSym Q n : ZMod n))

def selectedStopGuardsAStarBool (n k : ℕ) : Bool :=
  decide (¬ (1 < (selfridgeD k).natAbs.gcd n ∧ (selfridgeD k).natAbs.gcd n < n) ∧
    (methodAStarQ k).natAbs.gcd n = 1)

theorem lucasV2QBool_spec (n : ℕ) (P Q : ZMod n) :
    lucasV2QBool n P Q = true ↔ LucasV2Q n P Q := by
  simp [lucasV2QBool, LucasV2Q]

theorem eulerJacobiQBool_spec (n : ℕ) (Q : ℤ) :
    eulerJacobiQBool n Q = true ↔ EulerJacobiQ n Q := by
  simp [eulerJacobiQBool, EulerJacobiQ]

theorem selectedStopGuardsAStarBool_spec (n k : ℕ) :
    selectedStopGuardsAStarBool n k = true ↔
      NoProperFactorAt n k ∧ (methodAStarQ k).natAbs.gcd n = 1 := by
  simp only [selectedStopGuardsAStarBool, decide_eq_true_eq, NoProperFactorAt]

/-- Relational wrapper for Method A* tests. -/
def GuardedAcceptsAStar (base : ℕ → Prop)
    (lucas : (n : ℕ) → ℤ → ℤ → Prop) (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, InputGuardsAStar n k ∧ base n ∧ lucas n (methodAStarP k) (methodAStarQ k)

/-- Total executable wrapper for Method A* tests. -/
def guardedAStarBool (base : ℕ → Bool)
    (lucas : (n : ℕ) → ℤ → ℤ → Bool) (n : ℕ) : Bool :=
  if n = 2 then true
  else if 3 ≤ n ∧ Odd n ∧ n ≠ n.sqrt ^ 2 then
    match boundedFirstStop n with
    | none => false
    | some k =>
        selectedStopGuardsAStarBool n k && base n &&
          lucas n (methodAStarP k) (methodAStarQ k)
  else false

theorem guardedAStarBool_spec (base : ℕ → Bool)
    (lucas : (n : ℕ) → ℤ → ℤ → Bool)
    (baseP : ℕ → Prop) (lucasP : (n : ℕ) → ℤ → ℤ → Prop)
    (hb : ∀ n, base n = true ↔ baseP n)
    (hl : ∀ n P Q, lucas n P Q = true ↔ lucasP n P Q) (n : ℕ) :
    guardedAStarBool base lucas n = true ↔ GuardedAcceptsAStar baseP lucasP n := by
  by_cases htwo : n = 2
  · subst n
    simp [guardedAStarBool, GuardedAcceptsAStar]
  · unfold guardedAStarBool
    rw [if_neg htwo]
    by_cases hg : 3 ≤ n ∧ Odd n ∧ n ≠ n.sqrt ^ 2
    · rw [if_pos hg]
      have hnsq : ∀ a : ℕ, n ≠ a ^ 2 := (sqrt_guard_iff n).mp hg.2.2
      have hneq : n ≠ 9 := by
        intro hnine
        apply hnsq 3
        norm_num [hnine]
      cases hs : boundedFirstStop n with
      | none =>
          exact False.elim ((boundedFirstStop_ne_none hg.1 hg.2.1 hneq) hs)
      | some k =>
          simp only [Bool.and_eq_true, selectedStopGuardsAStarBool_spec, hb, hl]
          constructor
          · rintro ⟨⟨⟨hproper, hQ⟩, hbase⟩, hLucas⟩
            have hselected : Selected n k := selected_of_boundedFirstStop hs hproper
            exact Or.inr ⟨k, ⟨hg.1, hg.2.1, hnsq, hselected, hQ⟩, hbase, hLucas⟩
          · rintro (h2 | ⟨j, hinput, hbase, hLucas⟩)
            · exact False.elim (htwo h2)
            · obtain ⟨hj, hproper⟩ := (selected_iff_boundedFirstStop hg.1 hg.2.1 hneq).mp
                hinput.2.2.2.1
              have hjk : j = k := by rw [hs] at hj; exact Option.some.inj hj.symm
              subst j
              exact ⟨⟨⟨hproper, hinput.2.2.2.2⟩, hbase⟩, hLucas⟩
    · rw [if_neg hg]
      simp only [Bool.false_eq_true, false_iff]
      rintro (h2 | ⟨k, hinput, _hbase, _hLucas⟩)
      · exact htwo h2
      · exact hg ⟨hinput.1, hinput.2.1, (sqrt_guard_iff n).mpr hinput.2.2.1⟩

/-- Strong BPSW with Selfridge Method A*. -/
def bpswSSAStar (n : ℕ) : Bool :=
  guardedAStarBool strongMR2Bool
    (fun n P Q => strongLucasBool n (P : ZMod n) (Q : ZMod n)) n

def AcceptsSSAStar (n : ℕ) : Prop :=
  GuardedAcceptsAStar StrongMR2
    (fun n P Q => StrongLucas n (P : ZMod n) (Q : ZMod n)) n

theorem bpswSSAStar_spec (n : ℕ) : bpswSSAStar n = true ↔ AcceptsSSAStar n :=
  guardedAStarBool_spec strongMR2Bool
    (fun n P Q => strongLucasBool n (P : ZMod n) (Q : ZMod n))
    StrongMR2
    (fun n P Q => StrongLucas n (P : ZMod n) (Q : ZMod n))
    strongMR2Bool_spec
    (fun n P Q => strongLucasBool_spec n (P : ZMod n) (Q : ZMod n)) n

/-- Enhanced BPSW (Baillie-Fiori-Wagstaff 2021): Method A*, strong MR2,
strong Lucas, V_{n+1}(P, Q) = 2Q mod n, and Q^{(n+1)/2} = Q*(Q/n) mod n. -/
def bpswEnhanced2021 (n : ℕ) : Bool :=
  guardedAStarBool strongMR2Bool
    (fun n P Q =>
      strongLucasBool n (P : ZMod n) (Q : ZMod n) &&
      lucasV2QBool n (P : ZMod n) (Q : ZMod n) &&
      eulerJacobiQBool n Q) n

def AcceptsEnhanced2021 (n : ℕ) : Prop :=
  GuardedAcceptsAStar StrongMR2
    (fun n P Q =>
      (StrongLucas n (P : ZMod n) (Q : ZMod n) ∧
       LucasV2Q n (P : ZMod n) (Q : ZMod n)) ∧
      EulerJacobiQ n Q) n

theorem bpswEnhanced2021_spec (n : ℕ) :
    bpswEnhanced2021 n = true ↔ AcceptsEnhanced2021 n := by
  apply guardedAStarBool_spec strongMR2Bool _ StrongMR2 _ strongMR2Bool_spec
  intro m P Q
  simp only [Bool.and_eq_true, strongLucasBool_spec, lucasV2QBool_spec, eulerJacobiQBool_spec]

/-! ### 2. Algebraic identities for Lucas sequences over any commutative ring -/

theorem lucas_cassini {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q (n + 1) ^ 2 - P * lucasU P Q (n + 1) * lucasU P Q n +
      Q * lucasU P Q n ^ 2 = Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        lucasU P Q (n + 2) ^ 2 - P * lucasU P Q (n + 2) * lucasU P Q (n + 1) +
            Q * lucasU P Q (n + 1) ^ 2
            = (P * lucasU P Q (n + 1) - Q * lucasU P Q n) ^ 2 -
                P * (P * lucasU P Q (n + 1) - Q * lucasU P Q n) * lucasU P Q (n + 1) +
                Q * lucasU P Q (n + 1) ^ 2 := by rw [lucasU_step]
        _ = Q * (lucasU P Q (n + 1) ^ 2 - P * lucasU P Q (n + 1) * lucasU P Q n +
              Q * lucasU P Q n ^ 2) := by ring
        _ = Q * Q ^ n := by rw [ih]
        _ = Q ^ (n + 1) := by rw [pow_succ]; ring

theorem lucasV_double_eq {R : Type*} [CommRing R] (P Q : R) (m : ℕ) :
    lucasV P Q (2 * m) = (P ^ 2 - 4 * Q) * lucasU P Q m ^ 2 + 2 * Q ^ m := by
  have hC := lucas_cassini P Q m
  calc
    lucasV P Q (2 * m)
        = 2 * lucasU P Q (m + m + 1) - P * lucasU P Q (2 * m) := by
          rw [lucasV_eq, show 2 * m + 1 = m + m + 1 by omega]
    _ = 2 * (lucasU P Q (m + 1) * lucasU P Q (m + 1) - Q * lucasU P Q m * lucasU P Q m) -
          P * (lucasU P Q m * (2 * lucasU P Q (m + 1) - P * lucasU P Q m)) := by
          rw [lucasU_add_succ, lucasU_double, lucasV_eq]
    _ = (P ^ 2 - 4 * Q) * lucasU P Q m ^ 2 +
          2 * (lucasU P Q (m + 1) ^ 2 - P * lucasU P Q (m + 1) * lucasU P Q m +
            Q * lucasU P Q m ^ 2) := by ring
    _ = (P ^ 2 - 4 * Q) * lucasU P Q m ^ 2 + 2 * Q ^ m := by rw [hC]

/-! ### 3. Prime completeness for Method A* and Enhanced BPSW (2021) -/

section PrimeCompleteness

open QuadraticAlgebra

theorem prime_methodAStarQ_coprime {p k : ℕ} (hp : Nat.Prime p) (_hp2 : p ≠ 2)
    (hk : SelectedCore p k) : (methodAStarQ k).natAbs.gcd p = 1 := by
  cases k with
  | zero =>
      have hp2le := hp.two_le
      have hJ : jacobiSym (5 : ℤ) p = -1 := by
        simpa [selfridgeD] using hk.1
      by_contra hb
      change (5 : ℤ).natAbs.gcd p ≠ 1 at hb
      have hb' : (5 : ℤ).gcd p ≠ 1 := by
        simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hb
      have hZero := jacobiSym.eq_zero_iff.mpr ⟨by omega, hb'⟩
      rw [hJ] at hZero
      norm_num at hZero
  | succ k =>
      simpa [methodAStarQ] using prime_selectedCore_Q_coprime hp hk

theorem prime_inputGuardsAStar_of_selected {p k : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hk : Selected p k) : InputGuardsAStar p k := by
  refine ⟨?_, hp.odd_of_ne_two hp2, ?_, hk, prime_methodAStarQ_coprime hp hp2 hk.1⟩
  · have := hp.two_le
    omega
  · exact fun a => selectedCore_input_ne_square hk.1 a

theorem prime_ordinaryLucas_and_lucasV2Q_of_jacobi {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (P Q : ℤ) (hJ : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    OrdinaryLucas p (P : ZMod p) (Q : ZMod p) ∧
      LucasV2Q p (P : ZMod p) (Q : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let pv : ZMod p := P
  let qv : ZMod p := Q
  let A := QuadraticAlgebra (ZMod p) (-qv) pv
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  letI : CharP A p := charP_of_injective_algebraMap
    (R := ZMod p) (A := A) QuadraticAlgebra.algebraMap_injective p
  let w : A := omega
  let x : A := 2 * w - f pv
  have hw2 : w ^ 2 = f pv * w - f qv := by
    ext <;> simp [w, f, A, pow_two, algebraMap_eq]
  have hx2 : x ^ 2 = f (pv ^ 2 - 4 * qv) := by
    calc
      x ^ 2 = 4 * w ^ 2 - 4 * f pv * w + f pv ^ 2 := by dsimp [x]; ring
      _ = f (pv ^ 2 - 4 * qv) := by
        rw [hw2]
        simp only [map_sub, map_mul, map_pow, map_ofNat]
        ring
  have hEuler : (pv ^ 2 - 4 * qv) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p (P ^ 2 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa [pv, qv] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = -x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (pv ^ 2 - 4 * qv)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((pv ^ 2 - 4 * qv) ^ (p / 2)) * x := by rw [map_pow]
      _ = -x := by rw [hEuler, map_neg, map_one, neg_one_mul]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have htwoUnit : IsUnit (2 : A) := by
    have hh := (isUnit_iff_ne_zero.mpr htwo).map f
    simpa only [map_ofNat] using hh
  have htwoP : (2 : A) ^ p = 2 := by
    have hh := congrArg f (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hh
  have hpvP : (f pv) ^ p = f pv := by
    have hh := congrArg f (ZMod.pow_card pv)
    simpa only [map_pow] using hh
  have hwp : w ^ p = f pv - w := by
    apply htwoUnit.mul_left_cancel
    calc
      2 * w ^ p = (2 * w - f pv) ^ p + f pv := by
        rw [sub_pow_char, mul_pow, htwoP, hpvP]
        ring
      _ = -x + f pv := by rw [show 2 * w - f pv = x from rfl, hxp]
      _ = 2 * (f pv - w) := by dsimp [x]; ring
  have hfinal : w ^ (p + 1) = f qv := by
    calc
      w ^ (p + 1) = w ^ p * w := pow_succ w p
      _ = (f pv - w) * w := by rw [hwp]
      _ = f pv * w - w ^ 2 := by ring
      _ = f qv := by rw [hw2]; ring
  have hU : lucasU pv qv (p + 1) = 0 := by
    rw [lucasU_eq_im_omega_pow]
    have hh := congrArg QuadraticAlgebra.im hfinal
    simpa [w, f, A, algebraMap_eq] using hh
  have hU2 : lucasU pv qv (p + 2) = qv := by
    rw [lucasU_eq_im_omega_pow]
    have hfinal2 : w ^ (p + 2) = f qv * w := by
      rw [pow_succ, hfinal]
    have hh := congrArg QuadraticAlgebra.im hfinal2
    simpa [w, f, A, algebraMap_eq] using hh
  have hV : lucasV pv qv (p + 1) = 2 * qv := by
    rw [lucasV_eq, hU2, hU]
    ring
  exact ⟨hU, hV⟩

theorem prime_eulerJacobiQ {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ) :
    EulerJacobiQ p Q := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold EulerJacobiQ
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have he := legendreSym.eq_pow p Q
  rw [jacobiSym.legendreSym.to_jacobiSym] at he
  have heq : (p + 1) / 2 = p / 2 + 1 := by omega
  rw [heq, pow_succ, ← he]
  ring

theorem bpswEnhanced2021_accepts_prime {p : ℕ} (hp : Nat.Prime p) :
    bpswEnhanced2021 p = true := by
  apply (bpswEnhanced2021_spec p).mpr
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · obtain ⟨k, _hlt, hk⟩ := prime_exists_selected_lt hp hp2
    have hJ : jacobiSym (methodAStarP k ^ 2 - 4 * methodAStarQ k) p = -1 := by
      rw [methodAStar_discriminant]
      exact hk.1.1
    obtain ⟨hOrd, hV2Q⟩ := prime_ordinaryLucas_and_lucasV2Q_of_jacobi hp hp2
      (methodAStarP k) (methodAStarQ k) hJ
    exact Or.inr ⟨k, prime_inputGuardsAStar_of_selected hp hp2 hk,
      prime_implies_strongMR2 hp hp2,
      ⟨prime_ordinaryLucas_implies_strongLucas hp hOrd, hV2Q⟩,
      prime_eulerJacobiQ hp hp2 (methodAStarQ k)⟩

theorem bpswSSAStar_accepts_prime {p : ℕ} (hp : Nat.Prime p) :
    bpswSSAStar p = true := by
  have h := (bpswEnhanced2021_spec p).mp (bpswEnhanced2021_accepts_prime hp)
  apply (bpswSSAStar_spec p).mpr
  rcases h with h2 | ⟨k, hg, hMR, ⟨hSL, _⟩, _⟩
  · exact Or.inl h2
  · exact Or.inr ⟨k, hg, hMR, hSL⟩

end PrimeCompleteness

/-! ### 4. Unbounded FullNeighbourWitness extraction (from BPSW.GramFinish) -/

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

theorem package (B : ℕ) :
    ∃ v j P : ℕ, B ≤ lo v ∧ 13 ≤ lo v ∧ Law.{0} v j P ∧
      Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨c, hc, hp⟩ := primeMass
  obtain ⟨d₀, hd₀⟩ := BoxRate.small c hc
  have hn := NumberTests.numerical JointClosure.budget
  obtain ⟨d, ⟨K, hK⟩, hd⟩ := (hn.and_eventually (eventually_ge_atTop d₀)).exists
  obtain ⟨s₀, hs₀⟩ := hd₀ d hd K
  obtain ⟨s, ⟨params, hδ⟩, hm, hs⟩ :=
    (hK.and_eventually (hp.and (eventually_ge_atTop s₀))).exists
  have hs' : 100 ≤ s := by
    have := params.big
    have := params.wide
    omega
  obtain ⟨A, D, D₀, ε, hA, hD, hε, hw⟩ := hδ _ (BoxPrime.eta_pos hs' hc)
  obtain ⟨J, hJ, hmenu⟩ := CutoffMenu.exists_menu A D hε
  obtain ⟨t, hu⟩ := hw J hJ
  obtain ⟨menu, hmin, hrare⟩ := hmenu t
  obtain ⟨j, hj⟩ := hu menu hmin
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((SieveBridge.supply.{0} hD j).and (SieveBridgeCount.count.and (eventually_ge_atTop 13)))
  obtain ⟨m, hl, hr, ⟨v, hv, ⟨f⟩⟩, hmb⟩ :=
    (hm.and_eventually ((BoxPrime.eventual params hc (hs₀ s hs)).and
      (hj.and (eventually_ge_atTop (max M B))))).exists
  obtain ⟨b⟩ := BoxClosure.input f (hr hl)
  obtain ⟨⟨P, hP, _, law⟩, ht, h13⟩ := hM v (((le_max_left M B).trans hmb).trans hv)
  have hv1 : 1 ≤ v := by omega
  have hv8 : v ≤ v ^ 8 := le_self_pow₀ hv1 (by decide : (8 : ℕ) ≠ 0)
  have hB : B ≤ lo v :=
    (((le_max_right M B).trans hmb).trans hv).trans
      (hv8.trans (Nat.lt_two_pow_self (n := v ^ 8)).le)
  have he : 4 ≤ v ^ 8 := (by omega : 4 ≤ v).trans hv8
  exact ⟨v, j, P, hB,
    (by decide : 13 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) he),
    law, CleanClosure.package b hA hD hJ hε.le hrare (by omega) ht P hP⟩

section Master

open MasterCrt MasterBernoulli MasterAverage MasterEnergy JointBernoulli
open WordRange WordLabels TestSpectrum MixSuccess CutSample

variable {ι β κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {M : Finset β} {d : ℕ} [NeZero d] {l : Labels M} {P : Population ι l d}
    {T : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H : ℕ}
    {U : MixSuccess.Input P r T m J} {A : κ → Band P}

theorem product_of_plan (G : CutExperiment.Plan U A L H) :
    ∃ a ∈ T, ∃ A₀ : Finset ℕ, ∃ target Q : ℕ, ProductWitness A₀ {a} target d Q := by
  let good := masters l.S G.q (CutExperiment.event G) G.K G.θ
  let moduli := good.image modulus
  let w := MasterLaw.weight l.S G.p
  have hgood : good ⊆ l.S.powerset := Finset.filter_subset _ _
  have primeGood (S : Finset ℕ) (hS : S ∈ good) : Primes S :=
    fun _ hp => l.prime _ (Finset.mem_powerset.mp (hgood hS) hp)
  have properties (W : ℕ) (hW : W ∈ moduli) :
      W.primeFactors ∈ good ∧ Squarefree W := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨by rw [show (modulus S).primeFactors = S from
                Nat.primeFactors_prod (primeGood S hS)]
              exact hS,
      MasterLaw.squarefree (primeGood S hS)⟩
  have factors (W : ℕ) (hW : W ∈ moduli) : W.primeFactors ⊆ l.S :=
    Finset.mem_powerset.mp (hgood (properties W hW).1)
  have cop (W : ↥moduli) (i : ↥G.F) : i.val.Coprime W.val := by
    have h := MasterLaw.coprime_product (primeGood _ (properties W W.property).1)
      (G.primes _ i.property)
      (fun hi => Finset.disjoint_left.mp G.disj i.property (factors W W.property hi))
    rwa [show modulus W.val.primeFactors = W.val from
      Nat.prod_primeFactors_of_squarefree (properties W W.property).2] at h
  have hpos (W : ℕ) (hW : W ∈ moduli) : 0 ≤ w W :=
    MasterBernoulli.positive G.bounds _ (hgood (properties W hW).1)
  have hinc (W : ℕ) (hW : W ∈ moduli) : w W ≤ ∏ p ∈ W.primeFactors, G.p p :=
    MasterLaw.inclusion G.p G.bounds W (factors W hW)
  have hsize (W : ℕ) (hW : W ∈ moduli) : W.primeFactors.card ≤ G.K :=
    (Finset.mem_filter.mp (properties W hW).1).2.1
  have hp (W : ℕ) (hW : W ∈ moduli) (p : ℕ) (hp : p ∈ W.primeFactors) :
      P.w ≤ p ∧ p ≤ P.X ∧ 0 ≤ G.p p ∧ G.p p * (p : ℝ) ≤ G.a := by
    have h := factors W hW hp
    exact ⟨(P.hs p h).1, (P.hs p h).2, (G.bounds p h).1, G.hp p h⟩
  have hmassEq : (∑ W ∈ moduli, w W) = ∑ S ∈ good, bernoulliWeight l.S G.p S :=
    MasterLaw.image_mass l.prime G.p good hgood
  have htotal : ∑ W ∈ moduli, w W ≤ 1 := by
    rw [hmassEq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hgood
      (fun S hS _ => MasterBernoulli.positive G.bounds S hS)).trans_eq
        (MasterBernoulli.total l.S G.p)
  have hmass : 1 ≤ (G.Z : ℝ) * (∑ W ∈ moduli.attach, w W.val) := by
    rw [Finset.sum_attach moduli w, hmassEq, mul_comm]
    have hZ : (0 : ℝ) < G.Z := by exact_mod_cast G.hZ
    exact (div_le_iff₀ hZ).mp (MasterAverage.good_mass l.S G.p G.q
      (CutExperiment.event G) G.K G.hθ G.bounds
      (fun p hp => ⟨(G.thin p hp).1, (G.thin p hp).2.trans G.hrate1⟩)
      (CutExperiment.success G))
  letI : Nonempty ↥G.F := G.nonempty.to_subtype
  letI : ∀ W : ↥moduli, NeZero W.val := fun W => ⟨(properties W W.property).2.ne_zero⟩
  obtain ⟨W, _, hshort⟩ := MasterModulus.exists_modulus moduli (fun i : ↥G.F => i.val)
    w G.p moduli.attach Subtype.val_injective
    (fun i => G.primes _ i.property) (fun i => G.size _ i.property)
    (Nat.zero_lt_of_lt P.hX) G.hw G.hpow
    (fun W hW => (properties W hW).2) hsize cop G.ha hp hpos hinc htotal hmass G.diag G.gap
  rcases W with ⟨W, hW⟩
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hW
  have hSsub : S ⊆ l.S := Finset.mem_powerset.mp (hgood hS)
  have hSprime : Primes S := primeGood S hS
  have hchance : G.θ ≤ chance S G.q (CutExperiment.event G) :=
    (Finset.mem_filter.mp hS).2.2
  have copS (i : ℕ) (hi : i ∈ G.F) : i.Coprime (modulus S) :=
    MasterLaw.coprime_product hSprime (G.primes _ hi)
      (fun hh => Finset.disjoint_left.mp G.disj hi (hSsub hh))
  let b (i : ℕ) : (ZMod (modulus S))ˣ :=
    if hi : i ∈ G.F then ZMod.unitOfCoprime i (copS i hi) else 1
  have hb (i : ℕ) (hi : i ∈ G.F) : (b i : ZMod (modulus S)) = i := by
    rw [show b i = ZMod.unitOfCoprime i (copS i hi) from dif_pos hi, ZMod.coe_unitOfCoprime]
  have hb' :
      (fun i : ↥G.F => b i.val) =
        (fun i : ↥G.F => ZMod.unitOfCoprime i.val
          (cop ⟨modulus S, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩ i)) := by
    funext i
    exact Units.ext ((hb i.val i.property).trans (ZMod.coe_unitOfCoprime _ _).symm)
  letI : NeZero (modulus S) := ⟨(MasterLaw.squarefree hSprime).ne_zero⟩
  letI : NeZero (modulus (∅ : Finset ℕ)) := ⟨by simp [modulus]⟩
  have hprice : Fintype.card (NegFifteenClass.Char d ×
      NegFifteenClass.Char (modulus (∅ : Finset ℕ))) * G.Y ^ G.s ≤ d * 1 * G.Y ^ G.s := by
    have h1 : Fintype.card (NegFifteenClass.Char (modulus (∅ : Finset ℕ))) ≤ 1 :=
      (MasterDraw.char_bound (modulus (∅ : Finset ℕ))).trans_eq (by simp [modulus])
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (MasterDraw.char_bound d) h1)
  have hthin (i : ℕ) (hi : i ∈ S) : 0 ≤ G.q i ∧ G.q i ≤ G.rate :=
    G.thin i (hSsub hi)
  have hlaw := MasterAverage.restrict_law (S := S) (p := G.q)
    (fun i hi => ⟨(hthin i hi).1, (hthin i hi).2.trans G.hrate1⟩)
    (CutExperiment.event G)
  have hlower := G.lower.trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hchance _) G.hq)
  refine MasterDeletion.product_of_sparse (W := modulus S)
    (B := G.B) (D := P.k) (m := G.g) (h := G.h) (s := G.s)
    (t := G.t) (A := G.Y) (e := G.e) (l := G.step) (N := G.N) (k := G.k)
    (ρ := G.rate) (q₀ := G.quota)
    G.F b P.v CutSample.emptyUnit r (includeAt hSprime)
    ((NeZero.pos (R 0)).trans_le (G.hR 0))
    (fun a => (MasterDraw.char_bound (R a)).trans (G.hR a))
    G.hB G.hD G.hbin G.hsmall
    S (S.powerset.filter (CutExperiment.event G)) T id G.q (bernoulliWeight S G.q)
    G.hrate G.hrate1 G.hq hthin hlaw hlower G.need ?_ ?_
  · rw [hb']
    exact (Nat.mul_le_mul_right _ hprice).trans_lt hshort
  · intro sel hsel X hX hdel
    obtain ⟨hselS, hgood⟩ := Finset.mem_filter.mp hsel
    obtain ⟨a, ha, hbase, htests, rfl⟩ := hgood
    obtain ⟨c, ⟨o⟩⟩ := G.supply a ha hbase X hX hdel
    exact CutSample.ready_of_old hSprime b hb o htests (Finset.mem_powerset.mp hselS)

end Master

theorem product_of_package {v j P : ℕ} (law : Law.{0} v j P) (hlo : 13 ≤ lo v)
    (p : SieveClosure.Package v j P) :
    ∃ a ∈ primes v, ∃ A : Finset ℕ, ∃ target Q : ℕ, ProductWitness A {a} target p.d Q := by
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
  exact product_of_plan plan

/-- For every bound B, there exists a squarefree composite N with a prime
divisor a (B < a < N) satisfying all local FullNeighbourWitness conditions. -/
theorem full_with_large_prime_divisor (B : ℕ) :
    ∃ N a : ℕ, B < a ∧ 1 < a ∧ a < N ∧ a.Prime ∧ a ∣ N ∧ FullNeighbourWitness N := by
  obtain ⟨v, j, P, hB, hlo, law, ⟨p⟩⟩ := package B
  obtain ⟨a, ha, A, target, Q, h⟩ := product_of_package law hlo p
  have haS : a ∈ A ∪ {a} := Finset.mem_union_right _ (Finset.mem_singleton_self a)
  have haPrime := (h.primes a haS).1
  have hal : lo v < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
  have haA : a ∉ A := fun hA =>
    Finset.disjoint_left.mp h.disjoint hA (Finset.mem_singleton_self a)
  have hA : A.Nonempty := by
    by_contra hEmpty
    have he := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hc := h.two_le_card
    rw [he, Finset.empty_union, Finset.card_singleton] at hc
    omega
  obtain ⟨r, hr⟩ := hA
  have hprodPos : 0 < ∏ i ∈ A, i :=
    Finset.prod_pos fun i hi => (h.primes i (Finset.mem_union_left _ hi)).1.pos
  have hrPrime := (h.primes r (Finset.mem_union_left _ hr)).1
  have hprod : 1 < ∏ i ∈ A, i :=
    hrPrime.one_lt.trans_le (Nat.le_of_dvd hprodPos (Finset.dvd_prod_of_mem id hr))
  have heq : A ∪ {a} = insert a A := by ext i; simp
  have haN : a < candidate A {a} := by
    rw [candidate, heq, Finset.prod_insert haA]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hprod haPrime.pos
  exact ⟨candidate A {a}, a, hB.trans_lt hal, haPrime.one_lt, haN, haPrime,
    Finset.dvd_prod_of_mem id haS, fullNeighbourWitness_of_product h⟩

/-! ### 5. Every FullNeighbourWitness passes all six BPSW variants -/

theorem transfer_squarefree {n : ℕ} (h : Squarefree n) (x : ℤ)
    (hx : ∀ p : ℕ, Nat.Prime p → p ∣ n → (x : ZMod p) = 0) :
    (x : ZMod n) = 0 := by
  rw [← Nat.prod_primeFactors_of_squarefree h]
  apply intCast_zero_of_distinct_primes
  · exact fun p hp => (Nat.mem_primeFactors.mp hp).1
  · exact fun p hp => hx p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

theorem fullNeighbour_mr {n : ℕ} (h : FullNeighbourWitness n) :
    (2 : ZMod n) ^ ((n - 1) / 2) = -1 := by
  have h8 := h.residues.1
  have hz : (((2 : ℤ) ^ ((n - 1) / 2) - (-1) : ℤ) : ZMod n) = 0 := by
    apply transfer_squarefree h.squarefree
    intro p hp hpn
    letI : Fact p.Prime := ⟨hp⟩
    have hp8 := (h.prime_residues p hp hpn).1
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have hχ : jacobiSym 2 p = -1 := by
      rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp ho]
      norm_num
    have he := legendreSym.eq_pow p 2
    rw [jacobiSym.legendreSym.to_jacobiSym, hχ] at he
    have he' : (2 : ZMod p) ^ (p / 2) = -1 := by
      simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using he.symm
    obtain ⟨c, hc⟩ := h.predecessors p hp hpn
    have hk : (n - 1) / 4 = ((p - 1) / 4) * c := by
      apply Nat.mul_left_cancel (show 0 < 4 by decide)
      rw [← mul_assoc, show 4 * ((n - 1) / 4) = n - 1 by omega,
        show 4 * ((p - 1) / 4) = p - 1 by omega, hc]
    have hoc : Odd c :=
      (Nat.odd_mul.mp (hk ▸ (Nat.odd_iff.mpr (by omega) : Odd ((n - 1) / 4)) :
        Odd (((p - 1) / 4) * c))).2
    have hk' : (n - 1) / 2 = (p / 2) * c := by
      apply Nat.mul_left_cancel (show 0 < 2 by decide)
      rw [← mul_assoc, show 2 * ((n - 1) / 2) = n - 1 by omega,
        show 2 * (p / 2) = p - 1 by omega, hc]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
      sub_eq_zero, hk', pow_mul, he', hoc.neg_one_pow]
  simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
    sub_eq_zero] using hz

theorem fullNeighbour_lucas {n : ℕ} (h : FullNeighbourWitness n) :
    lucasU (1 : ZMod n) 4 ((n + 1) / 2) = 0 := by
  have h8 := h.residues.1
  have hz : ((lucasU (1 : ℤ) 4 ((n + 1) / 2) : ℤ) : ZMod n) = 0 := by
    apply transfer_squarefree h.squarefree
    intro p hp hpn
    have hpRes := h.prime_residues p hp hpn
    have hp8 := hpRes.1
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have h2 := Nat.coprime_two_left.mpr ho
    have h4 : (4 : ℤ).natAbs.Coprime p := by simpa using h2.pow_left 2
    have hu : IsUnit (2 : ZMod p) := by
      simpa using intCast_isUnit_of_coprime 2 p h2
    have hj : jacobiSym (1 - 4 * (4 : ℤ)) p = -1 := by
      rw [show 1 - 4 * (4 : ℤ) = selfridgeD 5 by decide]
      exact (selector_characters_of_residues hpRes).2
    have he := prime_lucasRatio_half_inert hp (by omega) 4 h4 hj
    let g := lucasRatio (1 : ZMod p) ((4 : ℤ) : ZMod p) (intCast_isUnit_of_coprime 4 p h4)
    have hg : g ^ ((p + 1) / 2) = 1 := by
      apply Units.ext
      simpa only [g, jacobiSym.at_four ho, Int.cast_one, map_one, Units.val_one,
        Units.val_pow_eq_pow_val] using he
    obtain ⟨c, hc⟩ := h.successors p hp hpn
    have hk : (n + 1) / 2 = ((p + 1) / 2) * c := by
      apply Nat.mul_left_cancel (show 0 < 2 by decide)
      rw [← mul_assoc, show 2 * ((n + 1) / 2) = n + 1 by omega,
        show 2 * ((p + 1) / 2) = p + 1 by omega, hc]
    rw [intCast_lucasU, Int.cast_one]
    apply (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hu (intCast_isUnit_of_coprime 4 p h4) _).mpr
    change g ^ ((n + 1) / 2) = 1
    rw [hk, pow_mul, hg, one_pow]
  simpa only [intCast_lucasU, Int.cast_one, Int.cast_ofNat] using hz

theorem fullNeighbour_eulerJacobi_four {n : ℕ} (h : FullNeighbourWitness n) :
    EulerJacobiQ n 4 := by
  unfold EulerJacobiQ
  have h8 := h.residues.1
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hmr : (2 : ZMod n) ^ ((n - 1) / 2) = -1 := fullNeighbour_mr h
  have hfour_pow : (4 : ZMod n) ^ ((n - 1) / 2) = 1 := by
    calc
      (4 : ZMod n) ^ ((n - 1) / 2)
          = ((2 : ZMod n) ^ 2) ^ ((n - 1) / 2) := by norm_num
      _ = ((2 : ZMod n) ^ ((n - 1) / 2)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (-1 : ZMod n) ^ 2 := by rw [hmr]
      _ = 1 := by ring
  have heq : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  have hj : jacobiSym (4 : ℤ) n = 1 := jacobiSym.at_four ho
  simp only [Int.cast_ofNat, hj, Int.cast_one, mul_one]
  rw [heq, pow_succ, hfour_pow, one_mul]

theorem fullNeighbour_lucasV_two_Q {n : ℕ} (h : FullNeighbourWitness n) :
    LucasV2Q n 1 4 := by
  unfold LucasV2Q
  have h8 := h.residues.1
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hU : lucasU (1 : ZMod n) 4 ((n + 1) / 2) = 0 := fullNeighbour_lucas h
  have hQpow : (4 : ZMod n) ^ ((n + 1) / 2) = 4 := by
    have hej := fullNeighbour_eulerJacobi_four h
    unfold EulerJacobiQ at hej
    have hj : jacobiSym (4 : ℤ) n = 1 := jacobiSym.at_four ho
    simpa only [Int.cast_ofNat, hj, Int.cast_one, mul_one] using hej
  have hN1 : n + 1 = 2 * ((n + 1) / 2) := by omega
  rw [hN1, lucasV_double_eq, hU, hQpow]
  ring

theorem fullNeighbour_passes_all_six {n : ℕ} (h : FullNeighbourWitness n) :
    bpswWW n = true ∧ bpswSW n = true ∧ bpswWS n = true ∧
      bpswSS n = true ∧ bpswSSAStar n = true ∧ bpswEnhanced2021 n = true := by
  have h8 := h.residues.1
  have hg : InputGuards n 5 := inputGuards_of_residues h.residues
  have hQ5 : selfridgeQ 5 = 4 := by decide
  have hP5 : methodAStarP 5 = 1 := by decide
  have hQ5star : methodAStarQ 5 = 4 := by
    change selfridgeQ 5 = 4
    exact hQ5
  have hgStar : InputGuardsAStar n 5 := by
    refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, ?_⟩
    simpa only [hQ5star, ← hQ5] using hg.2.2.2.2
  have hMR : StrongMR2 n := by
    refine ⟨2, (n - 1) / 4, by omega, Nat.odd_iff.mpr (by omega), Or.inr ⟨1, by decide, ?_⟩⟩
    rw [show 2 ^ 1 * ((n - 1) / 4) = (n - 1) / 2 by omega]
    exact fullNeighbour_mr h
  have hSL4 : StrongLucas n 1 4 := by
    exact ⟨1, (n + 1) / 2, by omega, Nat.odd_iff.mpr (by omega), Or.inl (fullNeighbour_lucas h)⟩
  have hSS_acc : AcceptsSS n := by
    refine Or.inr ⟨5, hg, hMR, ?_⟩
    simpa only [hQ5, Int.cast_ofNat] using hSL4
  have hEnh_acc : AcceptsEnhanced2021 n := by
    refine Or.inr ⟨5, hgStar, hMR, ?_⟩
    simp only [hP5, hQ5star, Int.cast_one, Int.cast_ofNat]
    exact ⟨⟨hSL4, fullNeighbour_lucasV_two_Q h⟩, fullNeighbour_eulerJacobi_four h⟩
  have hAStar_acc : AcceptsSSAStar n := by
    refine Or.inr ⟨5, hgStar, hMR, ?_⟩
    simpa only [hP5, hQ5star, Int.cast_one, Int.cast_ofNat] using hSL4
  exact ⟨(bpswWW_spec n).mpr (acceptsSS_implies_WW hSS_acc),
    (bpswSW_spec n).mpr (acceptsSS_implies_SW hSS_acc),
    (bpswWS_spec n).mpr (acceptsSS_implies_WS hSS_acc),
    (bpswSS_spec n).mpr hSS_acc,
    (bpswSSAStar_spec n).mpr hAStar_acc,
    (bpswEnhanced2021_spec n).mpr hEnh_acc⟩

end BPSW.Variants
