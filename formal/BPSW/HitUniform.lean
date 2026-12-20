import BPSW.HitPaid
import BPSW.HitSieve

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitSieve BPSW.HitCoins
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess BPSW.CutSample

namespace BPSW.HitUniform

variable {ι β : Type*} [Fintype ι] {d : ℕ} {M : Finset β} {l : Labels M}
    {P : Population ι l d} {a : Finset β}

theorem size (c : Cut P a) (h : c.T.card ≤ P.k) : modulus c.T ≤ P.X ^ P.k := by
  calc
    _ ≤ ∏ _i ∈ c.T, P.X := Finset.prod_le_prod' fun i hi =>
      (P.hs i (high_subset l a (c.subT hi))).2
    _ = _ ^ c.T.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (zero_lt_one.trans P.hX) h

variable {G : Pool ι d} (D : Paid G)
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {T X : Finset ℕ} {m J L H k t : ℕ} {e quota u : ℝ}

def full (G : Pool ι d) := Finset.univ.image G.b

/-- Both old-sample coin probability and error threshold are fixed
before the label draw. Only the two bounds on the retained size enter. -/
structure Scale (D : Paid G) (r : ∀ b, ℕ → (ZMod (R b))ˣ)
    (T : Finset ℕ) (m J L H k t : ℕ) (e quota u : ℝ) where
  E : ℕ
  A : ℕ
  N : ℕ
  Y : ℕ
  width : ℕ
  n : ℕ
  z : ℕ
  p : ℝ
  ζ : ℝ
  ε : ℝ
  hz : 0 ≤ ζ
  hm : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ E
  hA : E ∣ A
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ A
  hN : G.X ^ G.K ≤ 2 ^ N
  hn : n ≤ T.card
  quota_le : quota ≤ n
  hs : ε ≤ (D.F.card : ℝ)
  he : 0 ≤ e
  scaleF : (D.F.card : ℝ) * (cap D u * ζ) ≤ e^2
  hδ : ε ≤ (D.F.card : ℝ) * ζ
  power : (J : ℝ)^2 * ε ≤ D.F.card * ζ
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ D.F.card * ζ
  ht : 0 < t
  hH : t ^ G.K * G.X ^ (k - 1) ≤ H
  hY : 0 < Y
  bounds : Bounds d (G.X ^ G.K) Y width E A (cap D u) p ε
  rough : ∀ b ∈ T, Squarefree (R b) ∧ (R b).primeFactors.card ≤ width ∧ R b ≤ Y
  lift : ∀ b ∈ T, ∀ i ∈ full G, (r b i : ZMod (R b)) = i

variable [NeZero d] {D} (s : Scale D r T m J L H k t e quota u)

def Prepared (S : Finset ℕ) (hS : Primes S) : Prop :=
  2 ^ (Monoid.exponent (ZMod (modulus S))ˣ).factorization 2 ∣ s.A ∧
  Lists (full G) T G.v R D.target s.E s.A L (s.n+s.z) S hS

theorem old {a : Finset (ℕ ⊕ ι)} (U : Input (population G) r T m J)
    (c : Cut (population G) a)
    (hr : Retained c (D.F.image G.b) X D.target (cap D u) s.ζ)
    (hp : Prepared s c.T c.hT) (hl : loss U L H c ≤ s.z) :
    Nonempty (Old U (D.F.image G.b) X c L H k t e quota) := by
  letI : NeZero (modulus c.T) := nonzero c
  have hf : (D.F.image G.b).card = D.F.card := Finset.card_image_of_injective _ G.inj
  have hc : D.F.card ≤ (c.C.image (population G).b).card := hf ▸ Finset.card_le_card hr.sub
  have hd : (D.F.card : ℝ) * s.ζ ≤ c.δ := by
    rw [hr.error]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) s.hz
  have hsub : c.C.image (population G).b ⊆ full G :=
    Finset.image_mono G.b (Finset.subset_univ _)
  have hq := HitSieve.union_prob s.bounds
  refine ⟨{
    avoid := hr.avoid
    small := hr.small
    sub := hr.sub
    target := D.target
    paidRep := ?_
    primes := ?_
    old := hr.old
    hd := D.hd
    ht := D.ht
    ht2 := D.ht2
    p := s.p
    hp := s.bounds.hp.le
    hp1 := s.bounds.hp1
    A := s.A
    q := 1 - (1-s.p)^s.A
    eq := rfl
    hq := hq.1
    hq1 := hq.2
    E := s.E
    hm := s.hm
    hL := s.hA
    paid := s.paid
    label := hp.1
    ε := s.ε
    hε := s.bounds.he
    hδ := s.hδ.trans hd
    power := s.power.trans hd
    N := s.N
    n := s.n
    z := s.z
    hN := s.hN
    scale := s.scale.trans hd
    hn := s.hn
    quota_le := s.quota_le
    loss_le := hl
    sieve := HitSieve.supply c.hT c.y s.bounds (size c hr.small) hsub hr.bound
      (s.hs.trans (Nat.cast_le.mpr hc)) ((Finset.card_pos.mpr D.nonempty).trans_le hc)
      s.hY s.rough s.lift hp.2
    he := s.he
    scaleF := ?_
    htpos := s.ht
    hH := s.hH }⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact D.rep i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨G.prime i,D.sign i⟩
  · rw [hf,hr.error]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr.bound s.hz) (Nat.cast_nonneg _)) s.scaleF

end BPSW.HitUniform

#check @BPSW.HitUniform.size
#check @BPSW.HitUniform.old
#print axioms BPSW.HitUniform.size
#print axioms BPSW.HitUniform.old
