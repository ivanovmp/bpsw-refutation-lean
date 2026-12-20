import BPSW.WordPad

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.TestSpectrum BPSW.TestExceptional
open BPSW.WordLabels BPSW.WordPad BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.JointBernoulli Real

namespace BPSW.WordRange

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}

structure Population (ι : Type*) [Fintype ι] (l : Labels M) (d : ℕ) where
  b : ι → ℕ
  inj : Function.Injective b
  prime : ∀ i, (b i).Prime
  v : ℕ → (ZMod d)ˣ
  u : ∀ p : ℕ, ι → (ZMod p)ˣ
  unit : ∀ r ∈ l.S, ∀ i, (u r i : ZMod r) = b i
  labels : ι → Finset β
  p : β → ℝ
  prob : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1
  small : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ)
  X : ℕ
  w : ℕ
  hw : 0 < w
  hX : 1 < X
  hx : ∀ i, b i ≤ X
  hs : ∀ r ∈ l.S, w ≤ r ∧ r ≤ X
  pop : 93 * log X ≤ 100 * log (Fintype.card ι)
  ρ : ℝ
  R : ℝ
  η : ℝ
  hR : 0 < R
  hρ : 0 ≤ ρ
  rate : ρ * Fintype.card ι ≤ 8 * R
  hη : 0 ≤ η
  hi : ∀ i ∈ l.S.image l.tag, p i ≤ η
  k : ℕ
  D : ℕ
  width : ℕ
  hwid : ∀ i, (labels i).card ≤ width
  s : ℕ
  m : ℕ
  qmax : ℕ

variable {l : Labels M} (P : Population ι l d)

noncomputable def twist (ψ : Ch d) (i : ι) := ψ (Additive.ofMul (P.v (P.b i)))

theorem twist_div (x y : Ch d) : twist P (x/y) = twist P x / twist P y := by
  funext i
  simp only [twist, Pi.div_apply, AddChar.div_apply']

/-- Every deletion can choose its own two point sets, retained label set,
residue representatives and unnormalised error. -/
structure Cut (a : Finset β) where
  T : Finset ℕ
  subT : T ⊆ high l a
  hT : Primes T
  y : ℕ → (ZMod (modulus T))ˣ
  B : Finset ι
  C : Finset ι
  sub : B ⊆ C
  hy : ∀ i ∈ C, (y (P.b i) : ZMod (modulus T)) = P.b i
  induced : ∀ i ∈ B, P.labels i ⊆ a
  marginal : ∀ i ∈ B, (∏ r ∈ P.labels i, P.p r) = P.ρ
  degree : ∀ r, (B.filter fun i => r ∈ P.labels i).card ≤ P.D
  δ : ℝ
  positive : 0 ≤ δ
  room : P.R + (↑(P.s+1 : ℕ) : ℝ) * (1 + P.width * (P.D : ℝ)) + (P.m : ℝ) * P.D +
    1600 * (P.qmax : ℝ) ^ 2 * δ ≤ B.card

variable {P} {a : Finset β}

def near (c : Cut P a) (ψ : Ch d) (ν : Ch (modulus c.T)) :=
  (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i))‖ ^ 2)
    ≤ c.δ

theorem transfer (c : Cut P a) (ψ : Ch d) (ν : Ch (modulus c.T)) (hn : near c ψ ν) :
    (∑ i ∈ c.C, ‖1 - readWord l P.u (twist P ψ) (pad c.hT ν) i‖ ^ 2) ≤ c.δ := by
  unfold near at hn
  rw [Finset.sum_image P.inj.injOn] at hn
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hn
  intro i hi
  have ht := c.subT.trans (high_subset l a)
  have he := prod_eval c.hT ν l.S ht (c.y (P.b i)) (fun p => P.u p i) (P.b i)
    (c.hy i hi) (fun p hp => P.unit p (ht hp) i)
  unfold readWord twist
  rw [he]

variable (P)

structure Band where
  lo : ℕ
  hi : ℕ
  L : ℕ
  q : ℕ
  e : ℕ
  h : ℕ
  j : ℕ
  F : ℝ
  pos : 0 < L
  top : (hi : ℝ) < (L : ℝ) ^ (P.m+1)
  hq : 0 < q
  max : q ≤ P.qmax
  small : 1000 * log q ≤ log P.X
  hf : F = ↑(P.w ^ (e + 1) : ℕ)
  lower : 100 * log 2 ≤ log F / 3
  sep : 100 * log P.X ≤ log F
  cap : 23 * log ((2 : ℝ) ^ j * F) / (10 * log P.X) + 1 ≤ (P.X : ℝ) ^ (1 / 200 : ℝ)
  big : (↑(P.X ^ (P.k + P.k) : ℕ) : ℝ) ≤ 2 ^ j * F

variable {P}

def fits (A : Band P) (a : Finset β) : Prop :=
  (high l a).card ≤ P.k ∧ ∀ j : ℕ, 0 < j → j < A.q →
    A.L ^ ((P.s+1)*P.width) * P.X ^ A.h * (∏ r ∈ high l a, Nat.gcd (r - 1) j) *
      P.X ^ A.e ≤ A.lo

structure Failure (A : Band P) (a : Finset β) where
  c : Cut P a
  ψ : Ch d
  ν : Ch (modulus c.T)
  close : near c ψ ν
  lo : A.lo < mass (split c.hT).symm ν
  hi : mass (split c.hT).symm ν ≤ A.hi

variable {A : Band P}

theorem to_draw {E : Finset (Finset β)} (hE : E ⊆ M.powerset)
    (ht : ∀ a ∈ E, fits A a) (h : ∀ a ∈ E, Nonempty (Failure A a)) :
    Nonempty (WordTrim.Draw l P.u (twist P) P.labels E P.p (P.s + 1) P.X A.L A.q A.e
      P.k A.h P.m P.D P.width A.hi P.ρ P.R) := by
  let f := fun a ha => (h a ha).some
  let B (a : Finset β) := if ha : a ∈ E then (f a ha).c.B else ∅
  let C (a : Finset β) := if ha : a ∈ E then (f a ha).c.C else ∅
  let z (a : Finset β) : Word :=
    if ha : a ∈ E then pad (f a ha).c.hT (f a ha).ν else 1
  let t (a : Finset β) : Ch d := if ha : a ∈ E then (f a ha).ψ else 1
  have he (a) (ha : a ∈ E) : (∏ r ∈ high l a, orderOf (z a r)) =
      mass (split (f a ha).c.hT).symm (f a ha).ν := by
    simp only [z,dif_pos ha]
    exact prod_order_eq_mass _ _ _ (f a ha).c.subT
  refine ⟨⟨B,C,z,t,hE,P.prob,?_,?_,P.hwid,?_,?_,fun a ha => (ht a ha).1,?_,?_,A.top,?_,?_⟩⟩
  · intro a ha
    simpa only [B,dif_pos ha] using (f a ha).c.induced
  · intro a ha
    simpa only [B,dif_pos ha] using (f a ha).c.marginal
  · intro a ha
    simpa only [B,dif_pos ha] using (f a ha).c.degree
  · intro a ha
    simpa only [B,C,dif_pos ha] using (f a ha).c.sub
  · intro a ha r hr
    simp only [z,dif_pos ha]
    exact pad_off _ _ (fun h => hr ((f a ha).c.subT h))
  · intro a ha
    rw [he a ha]
    exact_mod_cast (f a ha).hi
  · intro a ha j hj hq
    rw [he a ha]
    exact ((ht a ha).2 j hj hq).trans_lt (f a ha).lo
  · intro a ha
    simp only [B,C,z,t,dif_pos ha]
    refine le_trans (add_le_add_right ?_ _) (f a ha).c.room
    have hh := transfer _ _ _ (f a ha).close
    have hq : (A.q : ℝ) ≤ P.qmax := by exact_mod_cast A.max
    exact mul_le_mul (by gcongr) hh (by positivity) (by positivity)

noncomputable def cost (A : Band P) : ℝ :=
  8 ^ (2 * (P.s + 1)) * (↑((A.L ^ 2) ^ ((P.s+1)*P.width) : ℕ) : ℝ) *
    (Fintype.card (Ch d) * (((A.hi : ℝ) ^ 2) ^ 3 * (2 : ℝ) ^ (P.k + P.k)) * (4 / (A.q : ℝ)) ^ P.s +
    (2 ^ P.k * P.η ^ (A.h + 1) + (Fintype.card (Ch d) : ℝ) * (A.q * (↑(A.j+1 : ℕ) : ℝ)) *
      A.F ^ (-68 / 100 : ℝ)))

/-- The probability includes the choice of deletion, residue representatives,
and both characters. No union bound over the deletions is used. -/
theorem rare [Nonempty ι] {E : Finset (Finset β)} (hE : E ⊆ M.powerset)
    (ht : ∀ a ∈ E, fits A a) (h : ∀ a ∈ E, Nonempty (Failure A a)) :
    ∑ a ∈ E, bernoulliWeight M P.p a ≤ Real.sqrt (cost A) := by
  obtain ⟨W⟩ := to_draw hE ht h
  have he := WordTrim.rare W P.hR P.hρ P.rate (fun ψ i => ψ.norm_apply _)
    (twist_div P) P.hw P.hX A.pos (by positivity) P.hs P.small P.b P.inj P.prime
    P.hx P.pop P.unit A.hq A.small A.j A.hf A.lower A.sep A.cap A.big P.hη P.hi
  exact Real.le_sqrt_of_sq_le he

end BPSW.WordRange

#check @BPSW.WordRange.twist_div
#check @BPSW.WordRange.transfer
#check @BPSW.WordRange.to_draw
#check @BPSW.WordRange.rare
#print axioms BPSW.WordRange.twist_div
#print axioms BPSW.WordRange.transfer
#print axioms BPSW.WordRange.to_draw
#print axioms BPSW.WordRange.rare
