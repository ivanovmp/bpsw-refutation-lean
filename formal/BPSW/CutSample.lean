import BPSW.CutSize
import BPSW.MixSuccess

set_option Elab.async false
set_option maxHeartbeats 500000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterPlacement BPSW.MasterDeletion BPSW.MixSuccess
open BPSW.NegFifteenSupport BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.CutSample

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} [NeZero d]
    {l : Labels M} {P : Population ι l d} {a : Finset β}
    {T F S X : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H t k : ℕ} {e quota : ℝ}

omit [NeZero d] in
theorem nonzero (c : Cut P a) : NeZero (modulus c.T) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (c.hT p hp).ne_zero⟩

/-- Arithmetic and numerical obligations for one cut. The character tests
are supplied simultaneously by the Bernoulli experiment. -/
structure Old (U : Input P r T m J) (F X : Finset ℕ) (c : Cut P a)
    (L H k t : ℕ) (e quota : ℝ) where
  avoid : Disjoint X c.T
  small : c.T.card ≤ P.k
  sub : F ⊆ c.C.image P.b
  target : ℕ
  paidRep : ∀ i ∈ c.C.image P.b, (P.v i : ZMod d) = i
  primes : ∀ i ∈ c.C.image P.b, i.Prime ∧ 13 < i ∧ Residues i
  old : ∀ i ∈ c.C.image P.b, OldConditions i target d (modulus c.T)
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 2 ≡ 1 [MOD d]
  p : ℝ
  hp : 0 ≤ p
  hp1 : p ≤ 1
  A : ℕ
  q : ℝ
  eq : q = 1 - (1-p)^A
  hq : 0 < q
  hq1 : q < 1
  E : ℕ
  hm : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ E
  hL : E ∣ A
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ A
  label : 2 ^ (Monoid.exponent (ZMod (modulus c.T))ˣ).factorization 2 ∣ A
  ε : ℝ
  hε : 0 ≤ ε
  hδ : ε ≤ c.δ
  power : (J : ℝ)^2 * ε ≤ c.δ
  N : ℕ
  n : ℕ
  z : ℕ
  hN : P.X ^ P.k ≤ 2 ^ N
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ c.δ
  hn : n ≤ T.card
  quota_le : quota ≤ n
  loss_le : loss U L H c ≤ z
  sieve : letI := nonzero c
          primeLists (split c.hT).symm (c.C.image P.b) T P.v c.y R r target E A L (n+z) p q ε
  he : 0 ≤ e
  scaleF : (F.card : ℝ) * c.δ ≤ e^2
  htpos : 0 < t
  hH : t ^ P.k * P.X ^ (k - 1) ≤ H

noncomputable def emptyUnit (_ : ℕ) : (ZMod (modulus ∅))ˣ := 1

theorem empty_rep (i : ℕ) : (emptyUnit i : ZMod (modulus ∅)) = i := by
  simp only [Finset.prod_empty]
  exact Subsingleton.elim _ _

/-- The prefix has already been paid for. In particular no retained
high position is excluded from the order threshold. -/
theorem ready_of_old (hS : Primes S) (b : ℕ → (ZMod (modulus S))ˣ)
    (hb : ∀ i ∈ F, (b i : ZMod (modulus S)) = i)
    {U : Input P r T m J} {c : Cut P a} (o : Old U F X c L H k t e quota)
    (hg : both U L H a) (hsel : WordLabels.high l a ⊆ S) :
    ready F b P.v emptyUnit r (includeAt hS) T X (WordLabels.high l a) P.k k t e quota := by
  letI : NeZero (modulus c.T) := nonzero c
  letI : ∀ i : c.T, NeZero i.val := fun i => ⟨(c.hT _ i.property).ne_zero⟩
  letI : ∀ i : c.T, IsCyclic (ZMod i.val)ˣ := fun i => by
    letI : Fact i.val.Prime := ⟨c.hT _ i.property⟩
    infer_instance
  have hc := c.subT.trans hsel
  have hP : Primes ∅ := by simp [Primes]
  have pl := place hS hP c.hT (by simp) (hc.trans Finset.subset_union_left)
    F X (WordLabels.high l a) P.k o.small (Finset.inter_subset_right.trans c.subT)
    (o.avoid.mono_right Finset.inter_subset_right) b emptyUnit c.y hb
    (fun i _ => empty_rep i) (fun i hi => CutSize.rep c i (o.sub hi))
  refine ⟨↥c.T,inferInstance,modulus c.T,inferInstance,(fun i : c.T => i.val),
    inferInstance,inferInstance,⟨{
      ρ := (split c.hT).symm
      y := c.y
      I := excluded S c.T
      place := pl
      B := c.C.image P.b
      sub := o.sub
      target := o.target
      hu := o.paidRep
      hy := CutSize.rep c
      primes := o.primes
      old := o.old
      hd := o.hd
      ht := o.ht
      ht2 := o.ht2
      p := o.p
      hp := o.hp
      hp1 := o.hp1
      L := o.A
      q := o.q
      eq := o.eq
      hq := o.hq
      hq1 := o.hq1
      E := o.E
      M := m
      hm := o.hm
      hL := o.hL
      paid := o.paid
      label := o.label
      ε := o.ε
      δ := c.δ
      hε := o.hε
      hδ := o.hδ
      N := o.N
      bound := L
      H := H
      n := o.n
      z := o.z
      hN := CutSize.char_prod c o.small o.hN
      scale := o.scale
      hn := o.hn
      quota := o.quota_le
      gap := hg.1 c
      test := fun _ => hg.2 c o.ε o.z o.hε o.hδ o.power o.loss_le
      sieve := o.sieve
      x := P.X
      he := o.he
      scaleF := o.scaleF
      hx := Nat.zero_lt_of_lt P.hX
      htpos := o.htpos
      hcard := CutSize.unit_card c
      hH := CutSize.threshold c o.htpos o.small o.hH S hc }⟩⟩

end BPSW.CutSample

#check @BPSW.CutSample.nonzero
#check @BPSW.CutSample.empty_rep
#check @BPSW.CutSample.ready_of_old
#print axioms BPSW.CutSample.nonzero
#print axioms BPSW.CutSample.empty_rep
#print axioms BPSW.CutSample.ready_of_old
