import BPSW.SieveLists
import BPSW.SieveRough
import BPSW.HitPlan

set_option Elab.async false
set_option maxHeartbeats 620000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitJoint BPSW.HitUniform
open BPSW.SieveLists BPSW.SieveRough BPSW.MasterAverage BPSW.MasterBernoulli

namespace BPSW.SieveSample

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] {G : Pool ι d}
    {D : Paid G} {T : Finset ℕ} {m J L H k t z Y : ℕ} {e quota u : ℝ}

def event (G : Pool ι d) (T : Finset ℕ) (z E A L total Y : ℕ) (S : Finset ℕ) :=
  S.card ≤ G.K → ∀ Q ⊆ S, Lower T d (modulus Q) z E A L total Y

variable (s : Scale D (rep T z) T m J L H k t e quota u)

theorem chance_ready (hd : ∀ p ∈ G.S, ¬ p ∣ d)
    (ht : ∀ p ∈ G.S, 2 ^ (p-1).factorization 2 ∣ s.E) (hA : 60 ∣ s.A)
    (hz : 2 ≤ z) (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ G.X < a) :
    chance G.S G.p (event G T z s.E s.A L (s.n+s.z) Y) ≤ chance G.S G.p (ready s) := by
  have hall (a) (ha : a ∈ T) : 13 < a ∧ a ≤ Y ∧ a ∉ full G := by
    refine ⟨(hT a ha).1,(hT a ha).2.1,?_⟩
    intro hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact (not_lt.mpr (G.hx i)) (hT _ ha).2.2
  unfold chance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S h
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp h
    have hh := Finset.mem_powerset.mp hs
    refine Finset.mem_filter.mpr ⟨hs,ready_of s S
      (fun p hp => (ht p (hh hp)).trans s.hA) ?_⟩
    intro hn Q hq hQ
    have hc : d.Coprime (modulus Q) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      exact ((hQ p hp).coprime_iff_not_dvd.mpr (hd p (hh (hq hp)))).symm
    have ho (p) (hp : Nat.Prime p) (h : p ∣ modulus Q) : 2 < p := by
      by_contra! hle
      have hh' : p = 2 := le_antisymm hle hp.two_le
      subst p
      have hbad := Nat.dvd_gcd ((by decide : 2 ∣ SievePaid.small).trans D.hd) h
      rw [hc.gcd_eq_one] at hbad
      exact Nat.prime_two.not_dvd_one hbad
    exact lists hQ D.hd hc ho D.ht D.ht2 s.bounds.hE s.hA hA
      (fun p hp => ht p (hh (hq hp))) hall hz (fun _ ha => SieveRough.eq ha)
      (he hn Q hq) G.v
  · intro S hs _
    exact positive G.prob S (Finset.mem_filter.mp hs).1

end BPSW.SieveSample

#check @BPSW.SieveSample.chance_ready
#print axioms BPSW.SieveSample.chance_ready
