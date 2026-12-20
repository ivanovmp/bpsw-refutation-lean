import BPSW.PrimeBand
import BPSW.PrimeTotient

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolEnergy BPSW.PoolCarrier BPSW.PrimeSift

namespace BPSW.PrimeCharge

variable {X L Z Q j r m : ℕ} {S F : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ} {Y : ℝ}

theorem reciprocal (hz : 1 < Z) (hq : Q^2 ≤ Z) (hs : ∀ r ∈ S, r.Prime ∧ Z < r ∧ r ≤ Z*2^j)
    (hu : m ≤ Q) (hm : IsPrimePow m) :
    (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ (j * (7056 / Real.log Z)) / m := by
  have hp := hm.pos
  have ht := Nat.totient_pos.mpr hp
  have hl := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < Z)
  have he (r) (hr : r ∈ progression S m) :
      r.Prime ∧ Z < r ∧ r ≤ Z*2^j ∧ Nat.ModEq m r 1 := by
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hr
    obtain ⟨ha,hb,hc⟩ := hs r hl
    exact ⟨ha,hb,hc,(Nat.modEq_iff_dvd' ha.one_lt.le).mpr hd |>.symm⟩
  refine (PrimeBand.upper 1 hz hp ((Nat.pow_le_pow_left hu 2).trans hq) j he).trans ?_
  rw [mul_div_assoc (j:ℝ) (7056 / Real.log Z)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  field_simp
  have hh : (m:ℝ) ≤ 2*m.totient := by exact_mod_cast PrimeTotient.power hm
  linarith only [hh]

noncomputable def fee (X : ℕ) (Y : ℝ) := 1764 * X / Real.log Y

theorem single {I : Finset ℕ} (a : ℕ) (hm : 0 < m) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/m) (hi : ∀ i ∈ I, i.Prime ∧ i ≤ X ∧ Nat.ModEq m i a) :
    (I.card:ℝ) ≤ fee X Y / m.totient := by
  have hn : Y ≤ scale 0 X m := by simpa [scale] using hx
  have hp := Real.log_pos hy
  have ht := Nat.totient_pos.mpr hm
  have hs : I ⊆ primes 0 X m a := by
    intro i h
    obtain ⟨hl,hu,he⟩ := hi i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl.pos,hu⟩,he⟩,hl⟩
  have hh := PrimeUpper.bound a (Nat.zero_le X) hm (hy.le.trans hn)
  rw [Nat.cast_zero,sub_zero] at hh
  rw [le_div_iff₀ (by positivity),fee,le_div_iff₀ hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
    (Nat.cast_nonneg _)) (Real.log_le_log (by linarith only [hy]) hn) hp.le (by positivity)).trans hh

def tag (b : Base) (F : Finset ℕ) (i : ℕ) := F ∩ b.U i

theorem many {I : Finset ℕ} (hm : 0 < m) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/m) (hi : ∀ i ∈ I, i.Prime ∧ i ≤ X)
    (hc : ∀ i ∈ I, ∀ j ∈ I, tag b F i = tag b F j → Nat.ModEq m j i) :
    (I.card:ℝ) ≤ (2:ℝ)^F.card * (fee X Y / m.totient) := by
  have he (i) (_ : i ∈ I) : tag b F i ∈ F.powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_left
  rw [Finset.card_eq_sum_card_fiberwise he,Nat.cast_sum]
  have hp := Real.log_pos hy
  calc
    _ ≤ ∑ _G ∈ F.powerset, fee X Y / m.totient := by
      refine Finset.sum_le_sum fun G _ => ?_
      by_cases hh : (I.filter fun i => tag b F i = G).Nonempty
      · obtain ⟨i,hh⟩ := hh
        obtain ⟨hil,hie⟩ := Finset.mem_filter.mp hh
        refine single i hm hy hx ?_
        intro j hj
        obtain ⟨hjl,hje⟩ := Finset.mem_filter.mp hj
        exact ⟨(hi _ hjl).1,(hi _ hjl).2,hc i hil j hjl (hie.trans hje.symm)⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,Nat.cast_zero]
      unfold fee
      positivity
    _ = _ := by simp

theorem charges (s : Data b w X) (hi : Primes b.I)
    (hf : F ∈ front b L) (hr : r.Prime) (hn : r ∉ b.M)
    (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/(L*r)) :
    (HitPool.links (active b F) w r:ℝ) ≤
      ((2 * fee X Y) * factor F) * (1/(r:ℝ)) := by
  obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hf
  have hs := Finset.mem_powerset.mp hu
  have hp : Primes F := fun _ h => s.prime _ (hs h)
  have hm := Nat.mul_pos (PoolResidue.pos hp) hr.pos
  have he : Y ≤ (X:ℝ)/(modulus F * r:ℕ) := by
    refine hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)
  let I := HitSpread.fibre w (active b F) r
  have hh (i) (h : i ∈ I) : (i ∈ b.I ∧ F ⊆ labels b i) ∧ r ∈ w i := by
    simpa only [I,HitSpread.fibre,active,Finset.mem_filter] using h
  have ha (i) (h : i ∈ I) := (hh i h).1.1
  have ht (i) (h : i ∈ I) (j) (hj : j ∈ I) (heq : tag b F i = tag b F j) :
      Nat.ModEq (modulus F*r) j i := by
    have hg : F ⊆ agree b i j := by
      intro q hq
      have h1 := (hh i h).1.2 hq
      have h2 := (hh j hj).1.2 hq
      have h3 : q ∈ b.U i ↔ q ∈ b.U j := by
        have h4 : q ∈ tag b F i ↔ q ∈ tag b F j := by rw [heq]
        simpa [tag,hq] using h4
      simp only [agree,labels,Finset.mem_union,Finset.mem_inter] at h1 h2 ⊢
      tauto
    have hd : Disjoint F {r} := Finset.disjoint_singleton_right.mpr (Finset.notMem_mono hs hn)
    have hq : Primes {r} := by simpa [Primes] using hr
    have hcrt := PoolProgression.crt (i := i) (j := j) hp hq hd
    rw [show modulus {r} = r by simp [modulus]] at hcrt
    refine hcrt fun q hq => ?_
    rcases Finset.mem_union.mp hq with hq|hq
    · exact s.localLow i (ha i h) j (ha j hj) q (hg hq)
    rw [Finset.mem_singleton.mp hq]
    exact s.localHigh i (ha i h) j (ha j hj) r (Finset.mem_inter.mpr ⟨(hh i h).2,(hh j hj).2⟩)
  have hfee : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  have hc := many hm hy he (fun i h => ⟨hi _ (ha i h),s.cap _ (ha i h)⟩) ht
  have hv := mul_le_mul_of_nonneg_left (PrimeTotient.factor hp hr (Finset.notMem_mono hs hn)) hfee
  refine hc.trans ?_
  convert hv using 1 <;> ring

end BPSW.PrimeCharge

#check @BPSW.PrimeCharge.reciprocal
#check @BPSW.PrimeCharge.single
#check @BPSW.PrimeCharge.many
#check @BPSW.PrimeCharge.charges
#print axioms BPSW.PrimeCharge.reciprocal
#print axioms BPSW.PrimeCharge.single
#print axioms BPSW.PrimeCharge.many
#print axioms BPSW.PrimeCharge.charges
