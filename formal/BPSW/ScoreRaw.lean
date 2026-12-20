import BPSW.ScoreSieve

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PrimeInput BPSW.MasterCrt BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange
open BPSW.NegFifteenFullNeighbours BPSW.ScoreSieve

namespace BPSW.ScoreRaw

variable {T Z B X H M z K : ℕ} {S R : Finset ℕ} {a : Pack S M z}

structure Source (X T Z B H K : ℕ) (S R : Finset ℕ) where
  I : Finset ℕ
  F : Finset ℕ
  w : ℕ → ℝ
  V : ℝ
  ht : 3 ≤ T
  hz : T ≤ Z
  hx : Z ≤ X
  hb : 1 < B
  hk : X ≤ H*T^K
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  small : ∀ i ∈ I, ∀ q ∈ S, q < i
  hp : Primes S
  hr : R ⊆ mid T Z
  pred : ∀ i ∈ I, i-1 ∈ F
  pos : ∀ u ∈ F, 0 ≤ w u
  cap : ∀ u ∈ F, w u ≤ V
  smooth : ∀ u ∈ F, 0 < w u → ∀ r : ℕ, r.Prime → r ∣ u → r ≤ T

variable (b : Source X T Z B H K S R)

noncomputable def lower := ∑ i ∈ b.I, b.w (i-1)
noncomputable def upper (a : Pack S M z) :=
  ∑ u ∈ b.F, b.w u * score T Z B K R a.U (u+1)
noncomputable def selected (a : Pack S M z) :=
  b.I.filter fun i => 0 < b.w (i-1) ∧ score T Z B K R a.U i < 1

theorem loss (ha : Valid a) :
    lower b ≤ upper b a + (selected b a).card*b.V := by
  let f (u : ℕ) := b.w u * score T Z B K R a.U (u+1)
  have hn (u) (hu : u ∈ b.F) : 0 ≤ f u :=
    mul_nonneg (b.pos u hu) (ScoreSieve.nonneg ha b.hp b.ht b.hb Z K R _)
  have hm : b.I.image (fun i => i-1) ⊆ b.F := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact b.pred _ hi
  have he : Set.InjOn (fun i => i-1) (b.I : Set ℕ) := by
    intro i hi j hj hh
    exact (Nat.sub_add_cancel (b.prime i hi).pos).symm.trans
      ((congrArg (fun t => t+1) hh).trans (Nat.sub_add_cancel (b.prime j hj).pos))
  have hs : (∑ i ∈ b.I, f (i-1)) ≤ upper b a := by
    rw [← Finset.sum_image he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hm (fun u h _ => hn _ h)
  refine le_trans ?_ (add_le_add hs le_rfl)
  rw [← nsmul_eq_mul,← Finset.sum_const,selected,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw := b.pred i hi
  have hh := hn _ hw
  split
  · exact (b.cap _ hw).trans (le_add_of_nonneg_left hh)
  rename_i h
  rw [add_zero]
  by_cases hp : 0 < b.w (i-1)
  · have hs' := le_of_not_gt (fun hl => h ⟨hp,hl⟩)
    rw [show f (i-1) = b.w (i-1)*score T Z B K R a.U i by
      unfold f; rw [Nat.sub_add_cancel (b.prime i hi).pos]]
    exact le_mul_of_one_le_right hp.le hs'
  exact (le_of_not_gt hp).trans hh

noncomputable def raw (ha : Valid a) : CleanSupply.Raw X T Z B H where
  I := selected b a
  ht := b.ht
  hz := b.hz
  hx := b.hx
  prime _ h := b.prime _ (Finset.mem_filter.mp h).1
  signs _ h := b.signs _ (Finset.mem_filter.mp h).1
  interval _ h := b.interval _ (Finset.mem_filter.mp h).1
  smooth i h := b.smooth _ (b.pred i (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2.1
  single := by
    intro i hi
    obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp hi
    exact ScoreMiddle.single b.ht b.hb (enough ha b.hp (b.prime i hi)
      (b.small i hi) b.ht b.hb b.hr h).1
  joint := by
    intro i hi
    obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp hi
    exact ScoreMiddle.joint b.ht (b.interval i hi).1 b.hk (enough ha b.hp (b.prime i hi)
      (b.small i hi) b.ht b.hb b.hr h).2

theorem size (ha : Valid a) (hv : 0 < b.V) {N : ℝ}
    (h : upper b a + N*b.V ≤ lower b) : N ≤ ((raw b ha).I.card:ℝ) :=
  le_of_mul_le_mul_right (le_of_add_le_add_left (h.trans (loss b ha))) hv

end BPSW.ScoreRaw

#check @BPSW.ScoreRaw.loss
#check @BPSW.ScoreRaw.raw
#check @BPSW.ScoreRaw.size
#print axioms BPSW.ScoreRaw.loss
#print axioms BPSW.ScoreRaw.raw
#print axioms BPSW.ScoreRaw.size
