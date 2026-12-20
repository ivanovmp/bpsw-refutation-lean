import BPSW.PairOverlap
import BPSW.TagRect
import BPSW.BandFamily

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairTags


open BPSW.BandGrid BPSW.BandFamily BPSW.TagChoice BPSW.TagDyad BPSW.MasterCrt

def tags (I : Finset ℕ) (P : ℕ → Finset ℕ) (y : ℕ) :=
  (Finset.univ.filter fun f : Tags I P => Nat.log 2 (product f) = y).image product

variable {K b y : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ}

theorem bounds (h : Family K b I P) (hg : 244 ≤ g K b) (y : ℕ) :
    ∀ a ∈ tags I P y, 0 < a ∧ 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ p : ℕ, p.Prime → p ∣ a → b^24 < p := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q h' => (Finset.mem_filter.mp (h.band i hi h')).2
  have hpos := TagChoice.positive hp f
  rw [← (Finset.mem_filter.mp hf).2,← pow_succ']
  refine ⟨hpos,Nat.pow_log_le_self _ hpos.ne',Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  intro p hprime hd
  obtain ⟨i,_,hi⟩ := (hprime.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp hd
  have he := ((Nat.dvd_prime (hp _ i.property _ (f i).property)).mp hi).resolve_left hprime.ne_one
  rw [he]
  exact (BandSize.lower (K := K) (b := b) (C := 24) hg i).2.trans_lt
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band _ i.property (f i).property)).1).1

theorem vector (h : Family K b I P) (hg : 1 ≤ g K b) (D B : ℕ → ℝ)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (y l : ℕ) :
    TagRect.vector I P S T D B y l =
      ∑ a ∈ tags I P y, PairFiber.F S T D B a l := by
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q h' => (Finset.mem_filter.mp (h.band i hi h')).2
  have ht := TagChoice.injective hp (BandFamily.disjoint h hg)
  rw [tags,Finset.sum_image ht.injOn,TagRect.vector]
  unfold PairFiber.F
  rw [Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun u h1 => ?_
  rw [Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun v h2 => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  have he : product f * l = u*v-1 ↔ u*v = 1+product f*l := by
    have := hu u h1 v h2
    omega
  simp only [matchAt,he,ite_and]

end BPSW.PairTags

#check @BPSW.PairTags.bounds
#check @BPSW.PairTags.vector
#print axioms BPSW.PairTags.bounds
#print axioms BPSW.PairTags.vector
