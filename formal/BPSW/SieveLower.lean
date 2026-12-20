import BPSW.SieveMain

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SievePaid BPSW.SieveScreen BPSW.SieveMain BPSW.SieveSubtract
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortCount BPSW.ShortSieve BPSW.SieveLists
open BPSW.NegFifteenFullNeighbours BPSW.SieveLift BPSW.SieveCoset

namespace BPSW.SieveLower

def indices (S : Finset ℕ) (z : ℕ) := S.powerset.filter fun W => modulus W ≤ z^441

noncomputable def loss (T Q : Finset ℕ) (d P z : ℕ) (w : ℕ → ℝ) (m : ℝ) :=
  err (indices (primes d P z Q) z) (price T w hits) density m + lifts T Q w

variable {T Q : Finset ℕ} {d P z E A L Y n : ℕ} {w : ℕ → ℝ} {K m : ℝ}

theorem lower (hw : Raw T P w K) (hQ : Primes Q) (hd : small ∣ d) (hz : 1 < z)
    (b A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ)
    (hm : 0 ≤ m) :
    m / (2 * factor z) - loss T Q d P z (weight w b d A H x) m ≤
      K * (tags T b d z A H x).card := by
  let S := primes d P z Q
  have hd' := (by decide : 12 ∣ small).trans hd
  obtain ⟨a,ha,hu⟩ := weights hd' P z Q hz.le (show Even 218 from ⟨109,rfl⟩)
  have he := fee_le (by decide : 217 ≤ 218)
  have hg (i) (hi : i ∈ S) : 0 ≤ density i ∧ density i ≤ 1 :=
    ⟨(local_bounds hd' hi).1,(local_bounds hd' hi).2.1.trans (by norm_num)⟩
  have hsub : ShortPair.lower a ⊆ indices S z := by
    intro W h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_union.mp h).elim (a.iu W) (a.ib W)),?_⟩
    simpa only [← pow_succ] using lower_level a hz.le W h
  have hpos := factor_pos hz
  have hmain : 1 / factor z ≤ model S density :=
    (div_le_iff₀' hpos).mpr (main hd P Q hz)
  have hfee : m / (2 * factor z) ≤ m * ((1-ShortTail.fee 218) * model S density) := by
    rw [show m / (2 * factor z) = m * ((1/2)*(1/factor z)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [he]) hmain
      (by positivity) (by linarith only [he])) hm
  refine le_trans ?_ (lower_count (screen hw hQ b d z A H x) a ha hu
    (by linarith only [he]) hg hm)
  rw [loss,← sub_sub]
  exact sub_le_sub (sub_le_sub hfee (Finset.sum_le_sum_of_subset_of_nonneg
    hsub (fun _ _ _ => abs_nonneg _))) le_rfl

/-- Only absolute errors at squarefree products up to z^441, plus
one forbidden lift at a time, need to be controlled. -/
def Control (T Q : Finset ℕ) (d P z E A L n Y : ℕ) (w : ℕ → ℝ) (K : ℝ) :=
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod (modulus Q))ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} →
    ∀ x : (ZMod (modulus Q))ˣ, ∃ m : ℝ, 0 ≤ m ∧
      K * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ m / (4 * factor z) ∧
      loss T Q d P z (weight w b d A H x) m ≤ m / (4 * factor z)

theorem lists (hw : Raw T P w K) (hQ : Primes Q) (hd : small ∣ d) (hz : 1 < z)
    (hc : Control T Q d P z E A L n Y w K) :
    Lower T d (modulus Q) z E A L n Y := by
  intro b hb hres hs H hh hi x
  obtain ⟨m,hm,hsize,herr⟩ := hc b hb hres hs H hh hi x
  apply le_of_mul_le_mul_left _ hw.pos
  refine hsize.trans (le_trans ?_ (lower hw hQ hd hz b A H x hm))
  rw [show m / (2 * factor z) = 2 * (m / (4 * factor z)) by ring]
  linarith only [herr]

end BPSW.SieveLower

#check @BPSW.SieveLower.lower
#check @BPSW.SieveLower.lists
#print axioms BPSW.SieveLower.lower
#print axioms BPSW.SieveLower.lists
