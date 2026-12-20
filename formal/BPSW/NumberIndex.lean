import BPSW.NumberAt

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.CleanScale BPSW.PrimeStage BPSW.CutoffMenu

namespace BPSW.NumberIndex

variable {A E B n N j t : ℕ}

theorem limits (hj : 192 ≤ j) (ha : A ≤ j) (he : E ≤ j) (hb : E^B ≤ j)
    (hn : n ≤ j) (hN : N ≤ j) (ht : j^7000 ≤ t) :
    (N*E)^2 ≤ j^384 ∧ 2*A*j^3072 ≤ t ∧
    192*A*(j^3072*E^B)^2 ≤ t ∧ 4*(A+1)*n*j^512 < j^3072 := by
  have hp : 1 < j := by omega
  have h0 : 0 < j := by omega
  have hw : 4*(A+1) ≤ j^3 := by
    have hu : A+1 ≤ j^2 := by nlinarith
    rw [pow_succ' j 2]
    exact Nat.mul_le_mul (by omega) hu
  refine ⟨?_,?_,?_,?_⟩
  · refine (Nat.pow_le_pow_left (Nat.mul_le_mul hN he) 2).trans ?_
    rw [← sq,← pow_mul]
    exact Nat.pow_le_pow_right h0 (by decide)
  · refine le_trans ?_ ht
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2 ≤ j by omega) ha)).trans ?_
    rw [← sq,← pow_add]
    exact Nat.pow_le_pow_right h0 (by decide)
  · refine le_trans ?_ ht
    refine (Nat.mul_le_mul (Nat.mul_le_mul hj ha)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) 2)).trans ?_
    rw [← sq,← pow_succ,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right h0 (by decide)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hn)) ?_
  rw [← pow_succ,← pow_add]
  exact Nat.pow_lt_pow_right hp (by decide)

theorem check {X T Z U P H W v z I V : ℕ} (x : Scalars X T Z U P H W)
    (a : Plan x v z) (s : Menu I) (i : Fin I)
    (hj : 192 ≤ j) (hv : 0 < V) (hc : cap x ≤ 3*x.t)
    (hm : a.m ≤ 2^(s.n i)) (hp : a.p = (↑(j^3072:ℕ):ℝ)/x.t)
    (hζ : a.ζ = 1/(j:ℝ)^128) (hε : a.ε = (x.t:ℝ)/(j:ℝ)^512)
    (hd : CleanNeeds.ceiling x ≤ 2^v)
    (ha : exponent s V i ≤ j) (he : s.E i ≤ j) (hb : s.E i^a.width ≤ j)
    (hn : 1+v+a.N+2*bits v ≤ j) (ht : j^7000 ≤ x.t) : At a s V i := by
  obtain ⟨h1,h2,h3,h4⟩ := limits hj ha he hb hn (by omega : a.N ≤ j) ht
  refine NumberAt.at_index x a s i (by omega : 0 < j) (by positivity) hv hc hm
    hp hζ hε h1 h2 h3 ?_ h4
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ a.hN))).trans ?_
  rw [hi,← pow_mul,← pow_add,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.NumberIndex

#check @BPSW.NumberIndex.limits
#check @BPSW.NumberIndex.check
#print axioms BPSW.NumberIndex.limits
#print axioms BPSW.NumberIndex.check
