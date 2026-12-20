import BPSW.MinorCount

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorKernel


open BPSW.ArcOrtho BPSW.ArcNodes BPSW.ArcTask BPSW.MinorCell
open scoped ComplexConjugate
variable {b Y a c : ℕ}

noncomputable def U (b Y : ℕ) := major (b^64) (b^64) Y (modulus b)

noncomputable def κ (b Y : ℕ) (z : ℤ) :=
  kernel (Finset.univ \ U b Y) (z:ZMod (ArcTask.modulus b))

noncomputable def window (Y : ℕ) := Finset.Icc (-(Y:ℤ)) (Y:ℤ)

theorem norm_le (b Y : ℕ) (z : ℤ) : ‖κ b Y z‖ ≤ 1 := by
  refine (norm_bound _ _).trans ?_
  have h := Finset.card_le_univ (Finset.univ \ U b Y)
  rw [ZMod.card] at h
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

theorem adjoint (b Y : ℕ) (z : ℤ) : κ b Y (-z) = conj (κ b Y z) := by
  simp only [κ,kernel,Int.cast_neg,mul_neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,
    map_div₀,map_sum,map_natCast]

theorem bound (hb : 1 ≤ b) (hy : 0 < Y) (hG : 2*Y < ArcTask.modulus b)
    (ha : Y ≤ a ∧ a < 2*Y) (hc : Y ≤ c ∧ c < 2*Y)
    {z : ℤ} (hz : z ∈ window Y) :
    ‖κ b Y (z-c+a)‖ ≤ (if z = (c:ℤ)-a then (1:ℝ) else 0) + 5*(b:ℝ)^192/Y := by
  let G := ArcTask.modulus b
  let p := ((↑(z-c+a:ℤ)):ZMod (ArcTask.modulus b))
  have he : p = 0 ↔ z = (c:ℤ)-a := by
    constructor
    · intro he'
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he'
      have hlt : |z-(c:ℤ)+a| < (G:ℤ) := by
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz
        unfold G
        rw [abs_lt]
        omega
      by_contra ht
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr
        (show z-c+a ≠ (0:ℤ) by omega)) (Int.natCast_dvd.mp hd)
      exact hlt.not_ge (by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hh)
    intro he'
    unfold p
    rw [show z-c+a = (0:ℤ) by omega,Int.cast_zero]
  have hh : κ b Y (z-c+a) = kernel Finset.univ p - kernel (U b Y) p := by
    rw [full,← ArcOrtho.split (U b Y) p,add_sub_cancel_left]
    rfl
  rw [hh]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_bound _ _).trans ?_))
  · simp only [full,he]
    split <;> simp
  have hp : 1 ≤ b^64 := one_le_pow₀ hb
  refine (ArcNodes.bound hy hp hp (by omega : Y ≤ ArcTask.modulus b)).trans_eq ?_
  push_cast
  ring

theorem sum_bound (hb : 1 ≤ b) (hy : 0 < Y) (hG : 2*Y < ArcTask.modulus b)
    (ha : Y ≤ a ∧ a < 2*Y) (hc : Y ≤ c ∧ c < 2*Y) :
    (∑ z ∈ window Y, ‖κ b Y (z-c+a)‖) ≤ 16*(b:ℝ)^192 := by
  refine (Finset.sum_le_sum (fun _ hz => bound hb hy hG ha hc hz)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  have h1 : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have h2 : (1:ℝ) ≤ (b:ℝ)^192 := one_le_pow₀ (by exact_mod_cast hb)
  have he : (window Y).card = 2*Y+1 := by rw [window,Int.card_Icc]; omega
  have hu : ((window Y).card:ℝ) * (5*(b:ℝ)^192/Y) ≤ 15*(b:ℝ)^192 := by
    rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (b:ℝ)^192)]
  split <;> linarith

theorem modulus {N k v y L V : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ}
    (h : Box b N k v y L V S T D B) : 2*2^y < ArcTask.modulus b := by
  obtain ⟨h0,h1,h2,h3⟩ := MinorCount.limits h
  have hl : 0 < L := (Nat.mul_pos (by positivity) h3).trans_le h2
  have hn := (Nat.le_mul_of_pos_left V hl).trans h.high
  unfold ArcTask.modulus
  rw [← h.hx]
  exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

end BPSW.MinorKernel

#check @BPSW.MinorKernel.norm_le
#check @BPSW.MinorKernel.adjoint
#check @BPSW.MinorKernel.bound
#check @BPSW.MinorKernel.sum_bound
#check @BPSW.MinorKernel.modulus
#print axioms BPSW.MinorKernel.norm_le
#print axioms BPSW.MinorKernel.adjoint
#print axioms BPSW.MinorKernel.bound
#print axioms BPSW.MinorKernel.sum_bound
#print axioms BPSW.MinorKernel.modulus
