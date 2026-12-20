import BPSW.CleanBatch
import BPSW.SieveClosure

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 920000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanNeeds

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

def ceiling (d : Scalars X T Z U B H W) := 8*X^(CutoffPaid.count d)

def limit (s : Menu J) (A : ℕ) (k : Fin J) := 2^(s.n k / A + 1)

structure Bounds (d : Scalars X T Z U B H W) (v j z L N c : ℕ) : Prop where
  hz : 1 < z
  hZ : z^441 ≤ radix v
  hd : (ceiling d)^4 ≤ cut v
  hX : X ≤ lo v
  hk : d.K ≤ v^9
  hx : v^30 ≤ Z
  ambient : X^d.K ≤ (hi v)^j
  hl : 0 < L
  hc : 0 < c
  size : 2*N*units (ceiling d) L c d.K v ≤ lo v
  rough : 8*hi v*units (ceiling d) L c d.K v ≤ z*lo v

theorem needs (b : Bounds d v j z L N c) (hc : limit s A w.q.k ≤ c) :
    Needs (pool w) v j P z (s.E w.q.k) L N c := by
  have hd : modulusD (family w) ≤ ceiling d := CutoffPaid.size w.q
  have he : units (modulusD (family w)) L c d.K v ≤ units (ceiling d) L c d.K v :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2))
  have hp := CutoffPaid.avoids w.q w.hp w.clear
  exact ⟨b.hz,b.hZ,(Nat.pow_le_pow_left hd _).trans b.hd,b.hX,b.hk,b.hx,
    hp.1,hp.2,fun _ h => PaidFamily.high (family w) h,b.ambient,b.hl,b.hc,
    fun r hr => (CutoffPool.torsion w.q w.ha r hr).trans hc,
    (Nat.mul_le_mul_left _ he).trans b.size,(Nat.mul_le_mul_left _ he).trans b.rough⟩

theorem tags_count (b : Bounds d v j z L N c) (hc : limit s A w.q.k ≤ c)
    (hv : 0 < v) (ht : lo v ≤ (primes v).card*v^30) : N ≤ (primes v).card := by
  letI : NeZero (modulusD (family w)) := ⟨(PaidModulus.positive _).ne'⟩
  exact tag_count (needs w b hc) hv ht

end BPSW.CleanNeeds

#check @BPSW.CleanNeeds.needs
#check @BPSW.CleanNeeds.tags_count
#print axioms BPSW.CleanNeeds.needs
#print axioms BPSW.CleanNeeds.tags_count
