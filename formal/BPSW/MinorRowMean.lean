import BPSW.MinorShift
import BPSW.MinorResiduePairs

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRowMean


open BPSW.MinorShift BPSW.MinorLine BPSW.MinorFrame

def modN (T : Finset ℕ) := ∏ p ∈ T, p
noncomputable def sigma (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1-1/(p:ℝ)^2)
noncomputable def row (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) : ℝ :=
  if allowed T z s d then 1/(modN T:ℝ) else 0
noncomputable def avg (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i : Fin m, f i.val) / m

variable {T : Finset ℕ} {z : ℕ → Vec}

theorem bounds (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) :
    0 ≤ row T z s d ∧ row T z s d ≤ 1/(modN T:ℝ) := by
  unfold row
  split <;> constructor <;> first | exact le_rfl | positivity

theorem count (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p)) :
    ((Finset.univ : Finset (Fin (modN T) × Fin (modN T))).filter
      (fun x => allowed T z x.1.val x.2.val)).card = ∏ p ∈ T, p*(p-1) := by
  have hh := MinorResiduePairs.card T ht (fun p => (z p).1) (fun p => (z p).2)
    (fun p hp => MinorShift.nonzero (ht p hp) (hz p hp))
  unfold modN
  refine Eq.trans ?_ hh
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter,allowed,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    dot,Int.cast_add,Int.cast_mul,Int.cast_natCast,ne_eq]

private theorem local_calc {p : ℕ} (hp : p.Prime) :
    ↑(p*(p-1):ℕ) * (1/(p:ℝ)) / p / p =
      (1-1/(p:ℝ)^2)*(1/((p:ℝ)+1)) := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp
  ring

theorem value (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p)) :
    avg (modN T) (fun s => avg (modN T) (row T z s)) =
      sigma T * ∏ p ∈ T, (1/((p:ℝ)+1)) := by
  have e : (∑ s : Fin (modN T), ∑ d : Fin (modN T), row T z s.val d.val) =
      ↑(∏ p ∈ T, p*(p-1):ℕ) * (1/(modN T:ℝ)) := by
    rw [← Fintype.sum_prod_type' (fun s d : Fin (modN T) => row T z s.val d.val)]
    simp only [row,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count ht hz]
  unfold avg
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,e]
  simp only [sigma,modN,Nat.cast_prod,div_eq_mul_inv,← Finset.prod_inv_distrib,one_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  simpa only [div_eq_mul_inv,one_mul] using local_calc (ht p hp)

end BPSW.MinorRowMean

#check @BPSW.MinorRowMean.bounds
#check @BPSW.MinorRowMean.count
#check @BPSW.MinorRowMean.value
#print axioms BPSW.MinorRowMean.bounds
#print axioms BPSW.MinorRowMean.count
#print axioms BPSW.MinorRowMean.value
