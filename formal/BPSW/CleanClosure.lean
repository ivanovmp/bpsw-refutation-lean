import BPSW.CleanPackage

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 920000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

open Filter BPSW.CutoffFiber

namespace BPSW.CleanClosure

/-- All data here precede the choice of the exceptional prime. -/
structure Input {J : ℕ} (s : Menu J) (A D D₀ v j : ℕ) (ε : ℝ) where
  X : ℕ
  T : ℕ
  Z : ℕ
  U : ℕ
  B : ℕ
  H : ℕ
  W : ℕ
  n : ℕ
  a : ℕ
  k : ℕ
  Y : ℝ
  d : Scalars X T Z U B H W
  width : d.D = D
  hy : 1 < Y
  hx : Y ≤ (X:ℝ)/Z
  hl : s.L^2 ≤ Z
  hk : 0 < k
  hw : (2^k)^(2^k)*X^2 ≤ W^k
  hh : H < B^n
  raw : CleanSupply.Raw X T Z U H
  mass : CleanSupply.feeAll X D₀ Z (2^a) Y +
    CutoffCarrier.feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ raw.I.card
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test d s A (2^a) v j i)

variable {J A D D₀ v j : ℕ} {s : Menu J} {ε : ℝ}

theorem package (h : Input s A D D₀ v j ε)
    (ha : 2 ≤ A) (hd : 16 ≤ D₀) (hJ : 0 < J) (hε : 0 ≤ ε)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hv : 0 < v) (ht : lo v ≤ (primes v).card*v^30)
    (P : ℕ) (hp : P = 1 ∨ P.Prime ∧ D₀ < P) : Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨w⟩ := CleanBatch.select (d := h.d) (a := h.a) (ε := ε)
    h.raw ha h.hy h.hx (by omega : 2 ≤ D₀) hp h.hl (by rw [h.width]; exact hs)
    hε hJ h.mass h.hk h.hw h.hh
  obtain ⟨b⟩ := h.tests w.q.k
  exact CleanPackage.package w b hv ht

theorem not_correct_ss (ha : 2 ≤ A) (D : ℕ) (hd : 16 ≤ D₀) (hε : 0 < ε)
    (h : ∀ J : ℕ, 0 < J → ∃ u : ℕ, ∀ s : Menu J, (∀ i, u ≤ s.n i) →
      ∃ j : ℕ, ∃ᶠ v : ℕ in atTop, Nonempty (Input s A D D₀ v j ε)) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  obtain ⟨J,hJ,hmenu⟩ := CutoffMenu.exists_menu A D hε
  obtain ⟨u,hu⟩ := h J hJ
  obtain ⟨s,hmin,hs⟩ := hmenu u
  obtain ⟨j,hj⟩ := hu s hmin
  apply SieveClosure.not_correct_ss (j := j) hd
  refine (hj.and_eventually (SieveBridgeCount.count.and (eventually_ge_atTop 1))).mono ?_
  rintro v ⟨⟨b⟩,ht,hv⟩ P hp _
  exact package b ha hd hJ hε.le hs hv ht P hp

end BPSW.CleanClosure

#check @BPSW.CleanClosure.package
#check @BPSW.CleanClosure.not_correct_ss
#print axioms BPSW.CleanClosure.package
#print axioms BPSW.CleanClosure.not_correct_ss
