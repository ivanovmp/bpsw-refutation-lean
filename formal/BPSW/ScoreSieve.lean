import BPSW.ScoreMiddle

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PrimeInput BPSW.MasterCrt BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange

namespace BPSW.ScoreSieve

variable {T Z B i M z K : ℕ} {S R : Finset ℕ}

noncomputable def hit (R : Finset ℕ) (i q : ℕ) : ℝ :=
  (if q ∣ i then 1 else 0) + (if q ∈ R ∧ q ∣ i+1 then 1/2 else 0)

noncomputable def score (T Z B K : ℕ) (R : Finset ℕ) (U : Family) (i : ℕ) :=
  (2:ℝ)^K * eval U (hit R i) + eval U (hit ∅ i) * ScoreMiddle.total T Z B i

theorem range (R : Finset ℕ) (i : ℕ) (hp : Primes S) :
    ∀ q ∈ S, 0 ≤ hit R i q ∧ hit R i q ≤ 1 := by
  intro q hq
  have he (hd : q ∣ i) (hh : q ∈ R ∧ q ∣ i+1) : False :=
    (hp q hq).not_dvd_one ((Nat.dvd_add_right hd).mp hh.2)
  unfold hit
  split_ifs with h hh <;> first | exact (he h hh).elim | norm_num

variable {a : Pack S M z}

theorem nonneg (ha : Valid a) (hp : Primes S) (ht : 3 ≤ T) (hb : 1 < B)
    (Z K : ℕ) (R : Finset ℕ) (i : ℕ) :
    0 ≤ score T Z B K R a.U i := by
  have he (F : Finset ℕ) : 0 ≤ eval a.U (hit F i) :=
    (ha _ (range F i hp)).pos.trans (ha _ (range F i hp)).hi
  exact add_nonneg (mul_nonneg (by positivity) (he R))
    (mul_nonneg (he ∅) (ScoreMiddle.nonneg ht hb i Z))

theorem prime (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i) (R : Finset ℕ) :
    model S (hit R i) = (1/2:ℝ)^(S.filter fun q => q ∈ R ∧ q ∣ i+1).card := by
  rw [model,← Finset.prod_const,Finset.prod_filter]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hd : ¬q ∣ i := fun h =>
    (hs q hq).ne ((Nat.prime_dvd_prime_iff_eq (hp q hq) hi).mp h)
  rw [hit,if_neg hd,zero_add]
  split <;> norm_num

theorem basic (ha : Valid a) (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i) :
    1 ≤ eval a.U (hit ∅ i) := by
  apply le_trans _ (ha _ (range ∅ i hp)).hi
  simp [prime hp hi hs]

theorem enough (ha : Valid a) (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i)
    (ht : 3 ≤ T) (hb : 1 < B) (hr : R ⊆ mid T Z)
    (h : score T Z B K R a.U i < 1) :
    ScoreMiddle.total T Z B i ≤ 1 ∧ K ≤ (medium T Z i).card := by
  have he := ha _ (range R i hp)
  have hn := ScoreMiddle.nonneg ht hb i Z
  unfold score at h
  constructor
  · have hh := mul_le_mul_of_nonneg_right (basic ha hp hi hs) hn
    linarith only [hh,h,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^K) (he.pos.trans he.hi)]
  by_contra! hh
  have hu : (S.filter fun q => q ∈ R ∧ q ∣ i+1) ⊆ medium T Z i := by
    intro q hq
    obtain ⟨hl,hm,hd⟩ := Finset.mem_filter.mp hq
    have hg := hr hm
    exact Finset.mem_inter.mpr ⟨hg,Finset.mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp q hl,hd,by omega⟩,(Finset.mem_filter.mp hg).1⟩⟩
  have hm : 1 ≤ (2:ℝ)^K * eval a.U (hit R i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he.hi (by positivity))
    rw [prime hp hi hs,div_pow,one_pow,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hu).trans hh.le)
  exact (not_le.mpr h) (hm.trans (le_add_of_nonneg_right (mul_nonneg
    (zero_le_one.trans (basic ha hp hi hs)) hn)))

end BPSW.ScoreSieve

#check @BPSW.ScoreSieve.range
#check @BPSW.ScoreSieve.nonneg
#check @BPSW.ScoreSieve.prime
#check @BPSW.ScoreSieve.basic
#check @BPSW.ScoreSieve.enough
#print axioms BPSW.ScoreSieve.range
#print axioms BPSW.ScoreSieve.nonneg
#print axioms BPSW.ScoreSieve.prime
#print axioms BPSW.ScoreSieve.basic
#print axioms BPSW.ScoreSieve.enough
