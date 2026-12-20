import BPSW.BalanceCount
import BPSW.MassConvolution
import BPSW.SlotPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortCount BPSW.PrimeModel

namespace BPSW.BalancePack

variable {w M : ℕ} (a : Pack (PrimeMask.mask 1 w) M w)

noncomputable def smooth (n : ℕ) : ℝ :=
  eval a.U (test Nat.primeFactors n) / eval a.U inv

private theorem inv_sandwich (ha : ShortRange.Valid a) : Sandwich a inv :=
  ha inv (fun _ hi => ⟨(PrimeMask.limits hi).1, (PrimeMask.limits hi).2.1.trans (by norm_num)⟩)

private theorem test_sandwich (ha : ShortRange.Valid a) (n : ℕ) :
    Sandwich a (test Nat.primeFactors n) :=
  ha _ (fun i _ => by unfold test; split <;> norm_num)

private theorem mask_eq (w : ℕ) : PrimeMask.mask 1 w = MassRough.small w := by
  ext p
  rw [PrimeMask.mem, MassRough.small, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hw, _⟩
    exact ⟨⟨hp.pos, hw⟩, hp⟩
  · rintro ⟨⟨_, hw⟩, hp⟩
    exact ⟨hp, hw, fun h => hp.ne_one (Nat.eq_one_of_dvd_one h)⟩

theorem lower (ha : ShortRange.Valid a) : MassClass.V w ≤ eval a.U inv :=
  (inv_sandwich a ha).hi

theorem nonneg (ha : ShortRange.Valid a) (n : ℕ) : 0 ≤ smooth a n := by
  have hs := test_sandwich a ha n
  have hi := inv_sandwich a ha
  exact div_nonneg (hs.pos.trans hs.hi) (hi.pos.trans hi.hi)

theorem bound (hw : 1 < w) (ha : ShortRange.Valid a) {e : ℝ} (he : Error a inv e)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1/2) (L : ℕ) :
    (∑ n ∈ Finset.Icc 1 L, |smooth a n - MassConvolution.U w n (SlotPrice.C w)|) ≤
      3 * e * L + 2 * ((M : ℝ)*w/MassClass.V w) := by
  let V := MassClass.V w
  let Q := eval a.U inv
  let E := (M : ℝ)*w/V
  let f (n : ℕ) := test Nat.primeFactors n
  let R (n : ℕ) := model (PrimeMask.mask 1 w) (f n)
  let eu (n : ℕ) := eval a.U (f n)
  let eb (n : ℕ) := eval a.B (f n)
  have hV : 0 < V := (SlotEuler.upper hw).1
  have hVQ : V ≤ Q := lower a ha
  have hQ : 0 < Q := hV.trans_le hVQ
  have he' : -eval a.B inv ≤ e*Q := he
  have hgap : (Q-V)/Q ≤ e :=
    (div_le_iff₀ hQ).2 ((inv_sandwich a ha).lo.trans he')
  have hQ₂ : Q ≤ 2*V := by
    have hg : Q-V ≤ e*Q := (inv_sandwich a ha).lo.trans he'
    have hm := mul_le_mul_of_nonneg_right he₁ hQ.le
    linarith only [hg, hm]
  have hR (n : ℕ) : MassConvolution.U w n (SlotPrice.C w) = R n / V := by
    unfold MassConvolution.U SlotPrice.C R f
    rw [← mask_eq, ShortCount.avoid]
    split <;> simp [V]
  have hpoint (n : ℕ) :
      |smooth a n - MassConvolution.U w n (SlotPrice.C w)| ≤ -eb n/Q + e*(eu n/V) := by
    have hs := test_sandwich a ha n
    have hu : 0 ≤ (eu n - R n)/Q := div_nonneg (sub_nonneg.mpr hs.hi) hQ.le
    have hv : 0 ≤ ((Q-V)/Q)*(R n/V) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hVQ) hQ.le) (div_nonneg hs.pos hV.le)
    rw [hR]
    change |eu n/Q - R n/V| ≤ _
    have hid : eu n/Q - R n/V = (eu n - R n)/Q - ((Q-V)/Q)*(R n/V) := by
      field_simp [hQ.ne', hV.ne']
      ring
    rw [hid]
    refine (abs_le.mpr ⟨?_, ?_⟩).trans (add_le_add
      (div_le_div_of_nonneg_right hs.lo hQ.le) (mul_le_mul hgap
        (div_le_div_of_nonneg_right hs.hi hV.le) (div_nonneg hs.pos hV.le) he₀))
    · linarith only [hu]
    · linarith only [hv]
  have hwnd : (1 : ℝ) ≤ w := by exact_mod_cast hw.le
  have hmassU : (∑ n ∈ Finset.Icc 1 L, eu n) ≤ 2*(L : ℝ)*V + (M : ℝ)*w := by
    have h := (abs_le.mp (BalanceCount.upto a.U a.iu a.lu L)).2
    change (∑ n ∈ Finset.Icc 1 L, eu n) - (L : ℝ)*Q ≤ M at h
    have hm := mul_le_mul_of_nonneg_left hQ₂ (Nat.cast_nonneg L)
    have hMw := le_mul_of_one_le_right (Nat.cast_nonneg M) hwnd
    linarith only [h, hm, hMw]
  have hmassB : -(∑ n ∈ Finset.Icc 1 L, eb n) ≤ e*Q*L + (M : ℝ)*w := by
    have h := (abs_le.mp (BalanceCount.upto a.B a.ib a.lb L)).1
    push_cast at h
    change -((M : ℝ)*w) ≤ (∑ n ∈ Finset.Icc 1 L, eb n) - (L : ℝ)*eval a.B inv at h
    have hm := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg L)
    linarith only [h, hm]
  have hsumU : (∑ n ∈ Finset.Icc 1 L, e*(eu n/V)) ≤ 2*e*L + e*E := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmassU hV.le) he₀).trans_eq ?_
    dsimp only [E]
    field_simp [hV.ne']
  have hsumB : (∑ n ∈ Finset.Icc 1 L, -eb n/Q) ≤ e*L + E := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    calc
      _ ≤ (e*Q*L + (M : ℝ)*w)/Q := div_le_div_of_nonneg_right hmassB hQ.le
      _ = e*L + (M : ℝ)*w/Q := by
        field_simp [hQ.ne']
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg w)) hV hVQ)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 L, (-eb n/Q + e*(eu n/V)) :=
      Finset.sum_le_sum fun n _ => hpoint n
    _ ≤ (e*L + E) + (2*e*L + e*E) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hsumB hsumU
    _ ≤ 3*e*L + 2*E := by
      have hE : 0 ≤ E := div_nonneg (by positivity) hV.le
      have hm := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith only [he₁]) hE
      linarith only [hm]

end BPSW.BalancePack

#check @BPSW.BalancePack.smooth
#check @BPSW.BalancePack.lower
#check @BPSW.BalancePack.nonneg
#check @BPSW.BalancePack.bound
#print axioms BPSW.BalancePack.smooth
#print axioms BPSW.BalancePack.lower
#print axioms BPSW.BalancePack.nonneg
#print axioms BPSW.BalancePack.bound
