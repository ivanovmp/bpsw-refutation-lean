import BPSW.CutoffDiscount
import BPSW.CutoffMarkov
import BPSW.CutoffFresh

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffFresh BPSW.CutoffMarkov BPSW.CutoffAverage

namespace BPSW.CutoffStep

variable {L Q D E A n R : ℕ} {S : Finset (Grid D L)}

theorem exact_cost (Q E : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {x : Grid D L} (h : ∀ p ∈ P, ∀ i, ¬p ∣ res (x i)) :
    cost (Q * (∏ p ∈ P, p)^E) x = cost Q x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (res (x i)).Coprime ((∏ p ∈ P, p)^E) := by
    refine Nat.Coprime.pow_right E (Nat.coprime_prod_right_iff.mpr fun p hh => ?_)
    exact ((hp p hh).coprime_iff_not_dvd.mpr (h p hh i)).symm
  have he : Nat.gcd (res (x i)) (Q * (∏ p ∈ P, p)^E) = Nat.gcd (res (x i)) Q := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((hc.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  rw [he]

noncomputable def gain (D R : ℕ) := Real.exp (-(96 * (D:ℝ) * R))

theorem gain_pos (D R : ℕ) : 0 < gain D R := Real.exp_pos _

theorem gain_le (D R : ℕ) : gain D R ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

variable [NeZero L]

theorem step (hl : 1 < L) (P : Finset ℕ) (hd : (Q * (∏ p ∈ P, p)^E) ∣ L)
    (he : 0 < E) (hq : ∀ p ∈ Q.primeFactors, p ≤ 2^n)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^n < p ∧ p ≤ 2^(n*R)) (hn : 2 ≤ n) (hr : 0 < R)
    {τ : ℝ} (ht : 96 * (A:ℝ) * D ≤ τ * R) (hs : Stable Q S) :
    ((S.filter fun x => ¬ cheap A (Q * (∏ p ∈ P, p)^E) (n*R) x).card:ℝ) ≤
      (1-gain D R)*S.card + gain D R * (Fintype.card (Grid D L)*τ) := by
  have hQ := (dvd_mul_right _ _).trans hd
  have hq' := Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)
  have hc (p) (h : p ∈ P) : p.Prime ∧ Q.Coprime p := by
    obtain ⟨ha,hb,_⟩ := hp p h
    exact ⟨ha,(ha.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr hb) (hq p (Nat.mem_primeFactors.mpr ⟨ha,hd,hq'.ne'⟩))).symm⟩
  let T := S.filter (cheap A Q (n*R))
  let C := cheap A (Q * (∏ p ∈ P, p)^E) (n*R) (D := D) (L := L)
  have hsub : front P T ⊆ S.filter C := by
    intro x hx
    obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,ht'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    unfold C cheap
    rw [exact_cost Q E (fun p hh => (hp p hh).1) hh]
    exact ht'
  have hdiv : (Q * ∏ p ∈ P, p) ∣ L :=
    (Nat.mul_dvd_mul_left Q (dvd_pow_self _ he.ne')).trans hd
  have hkeep : (S.card:ℝ) - Fintype.card (Grid D L) * τ ≤ T.card :=
    keep hl hQ hq (by omega) hr S ht
  have htot : ((S.filter C).card:ℝ) + (S.filter fun x => ¬ C x).card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) C
  have hmass : ((S.card:ℝ) - Fintype.card (Grid D L) * τ) * gain D R ≤ (S.filter C).card := by
    refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
    rw [many hl P hdiv hc (stable hs A (n*R))]
    exact mul_le_mul hkeep (CutoffDiscount.lower hn P hp) (gain_pos D R).le (Nat.cast_nonneg _)
  change ((S.filter fun x => ¬ C x).card:ℝ) ≤ _
  linarith only [hmass,htot]

end BPSW.CutoffStep

#check @BPSW.CutoffStep.exact_cost
#check @BPSW.CutoffStep.gain_pos
#check @BPSW.CutoffStep.gain_le
#check @BPSW.CutoffStep.step
#print axioms BPSW.CutoffStep.exact_cost
#print axioms BPSW.CutoffStep.gain_pos
#print axioms BPSW.CutoffStep.gain_le
#print axioms BPSW.CutoffStep.step
