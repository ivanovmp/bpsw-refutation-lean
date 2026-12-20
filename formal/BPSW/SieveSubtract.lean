import BPSW.SieveSample
import BPSW.ShortSieve

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SieveClass BPSW.SieveLists
open BPSW.ShortPair BPSW.ShortRange BPSW.ShortCount BPSW.ShortSieve

namespace BPSW.SieveSubtract

def hits (a : ℕ) := (a^2-1).primeFactors

variable {T S Q : Finset ℕ} {d z b A M : ℕ}
    {H : Subgroup (ZMod (modulus Q))ˣ} {x : (ZMod (modulus Q))ˣ}
    {w : ℕ → ℝ} {K : ℝ}

/-- The weight incorporates the paid and high cosets, prime support,
and any exceptional-prime balancing. S contains the remaining
neighbour restrictions. -/
structure Screen (T S Q : Finset ℕ) (b d z A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ)
    (x : (ZMod (modulus Q))ˣ) (w : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  prime : Primes Q
  bounds : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ K
  support : ∀ a ∈ T, 0 < w a → a.Prime ∧ a ≡ b [MOD d^2] ∧ meets a H x A ∧
    ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → ¬ p ∣ modulus Q → p ∣ a^2-1 → p ∈ S

noncomputable def lifts (T Q : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ Q, ∑ a ∈ T, if p^2 ∣ a+1 then w a else 0

theorem point (h : Screen T S Q b d z A H x w K) {a : ℕ} (ha : a ∈ T) :
    (if Disjoint S (hits a) then w a else 0) ≤
      (if Allowed a b d z A H x then K else 0) +
        ∑ p ∈ Q, if p^2 ∣ a+1 then w a else 0 := by
  have hw := h.bounds a ha
  have hu (p : ℕ) (_ : p ∈ Q) : 0 ≤ if p^2 ∣ a+1 then w a else 0 := by
    split <;> simp [hw.1]
  have hv := Finset.sum_nonneg hu
  have hk : 0 ≤ if Allowed a b d z A H x then K else 0 := by split <;> simp [h.pos]
  split
  · next hs =>
    rcases hw.1.eq_or_lt with he | hp
    · exact he.symm.trans_le (add_nonneg hk hv)
    obtain ⟨hprime,hpaid,hhigh,hmem⟩ := h.support a ha hp
    by_cases hl : ∀ p : ℕ, p.Prime → p ∣ modulus Q → ¬p^2 ∣ a+1
    · have he : Allowed a b d z A H x := by
        refine ⟨hprime,hpaid,hhigh,hl,?_⟩
        intro p hpr hle hd hpn
        by_contra hn
        have hpos := Nat.sub_pos_of_lt (one_lt_pow₀ hprime.one_lt (by decide : 2 ≠ 0))
        exact Finset.disjoint_left.mp hs (hmem p hpr hle hd hn hpn)
          (Nat.mem_primeFactors.mpr ⟨hpr,hpn,hpos.ne'⟩)
      rw [if_pos he]
      exact hw.2.trans (le_add_of_nonneg_right hv)
    · push Not at hl
      obtain ⟨p,hp',hd,hbad⟩ := hl
      have hh : p ∈ Q := by
        have hn := (MasterLaw.squarefree h.prime).ne_zero
        have hh := Nat.mem_primeFactors.mpr ⟨hp',hd,hn⟩
        rwa [show (modulus Q).primeFactors = Q from Nat.primeFactors_prod h.prime] at hh
      refine le_add_of_nonneg_of_le hk ?_
      simpa only [if_pos hbad] using Finset.single_le_sum hu hh
  · exact add_nonneg hk hv

theorem subtract (h : Screen T S Q b d z A H x w K) :
    count T w hits S - lifts T Q w ≤ K * (tags T b d z A H x).card := by
  rw [sub_le_iff_le_add,count,lifts,Finset.sum_comm,tags]
  have he : K * ((T.filter fun a => Allowed a b d z A H x).card : ℝ) =
      ∑ a ∈ T, if Allowed a b d z A H x then K else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ ha => point h ha

theorem lower_count (h : Screen T S Q b d z A H x w K)
    (a : Pack S M z) (ha : Valid a) {e m : ℝ} {g : ℕ → ℝ}
    (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hm : 0 ≤ m) :
    m * ((1-e) * model S g) - err (lower a) (price T w hits) g m - lifts T Q w ≤
      K * (tags T b d z A H x).card :=
  le_trans (sub_le_sub (estimate a ha hu he hg hm T w
    (fun i hi => (h.bounds i hi).1) hits).1 le_rfl) (subtract h)

end BPSW.SieveSubtract

#check @BPSW.SieveSubtract.point
#check @BPSW.SieveSubtract.subtract
#check @BPSW.SieveSubtract.lower_count
#print axioms BPSW.SieveSubtract.point
#print axioms BPSW.SieveSubtract.subtract
#print axioms BPSW.SieveSubtract.lower_count
