import BPSW.SlotCut

set_option Elab.async false
set_option maxHeartbeats 650000

open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.MarginScales

private theorem bits_ge {s m : ℕ} (hs : 100 ≤ s) : m ≤ bits s m := by
  have hs0 : 0 < s := by omega
  exact Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)

theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let a := SlotCut.index s m
      let k := b/d
      196 ≤ 2^a ∧ 442*a ≤ k ∧ 2*k+2 ≤ b/2 ∧ 1 ≤ k ∧ b ≤ 2*d*k := by
  filter_upwards [SlotCut.lower hs 196, SlotCut.small hs (442*d), eventually_ge_atTop (2*d)]
    with m hW hsmall hm
  let b := bits s m
  let a := SlotCut.index s m
  let k := b/d
  change 196 ≤ 2^a ∧ 442*a ≤ k ∧ 2*k+2 ≤ b/2 ∧ 1 ≤ k ∧ b ≤ 2*d*k
  have hmb : m ≤ b := bits_ge hs
  have hd0 : 0 < d := by omega
  have hb : d ≤ b := by omega
  have hk : 1 ≤ k :=
    (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [one_mul] using hb)
  have hlo : 442*a ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (calc
    _ = a*(442*d) := by ring
    _ ≤ m := hsmall
    _ ≤ b := hmb)
  have hdiv : k*d ≤ b := Nat.div_mul_le_self _ _
  have hk8 : 8*k ≤ b := calc
    _ = k*8 := by ring
    _ ≤ k*d := Nat.mul_le_mul_left k hd
    _ ≤ b := hdiv
  have hmid : 2*k+2 ≤ b/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have htop : b < (k+1)*d := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self k)
  refine ⟨hW, hlo, hmid, hk, ?_⟩
  calc
    _ ≤ (k+1)*d := htop.le
    _ ≤ (2*k)*d := Nat.mul_le_mul_right d (by omega)
    _ = _ := by ring

theorem decay {s : ℕ} (hs : 100 ≤ s) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      A * (↑(SlotCut.index s m+1:ℕ):ℝ)^2 ≤ δ * Real.log (↑(2*N s m:ℕ):ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℕ := max 1 ⌈4*A/(δ*Real.log 2)⌉₊
  filter_upwards [eventually_ge_atTop (max 1 (L^4))] with m hm
  obtain ⟨hm1, hmL⟩ := max_le_iff.mp hm
  let a := SlotCut.index s m
  have hmb : m ≤ bits s m := bits_ge hs
  have hLa : L ≤ a := (SlotCut.root s m L).mpr (hmL.trans hmb)
  have ha1 : 1 ≤ a := (le_max_left _ _).trans hLa
  have hab : a^4 ≤ bits s m := (SlotCut.root s m a).mp le_rfl
  have hac : (4*A/(δ*Real.log 2)) ≤ (a:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hLa))
  have hlarge : 4*A ≤ (δ*Real.log 2)*(a:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hd hlog2)).mp hac
  have hbitsPos := hm1.trans hmb
  have hN : 2*N s m = 2^(bits s m) := by
    rw [N, mul_comm, ← pow_succ, Nat.sub_add_cancel hbitsPos]
  have hLogN : Real.log (↑(2*N s m:ℕ):ℝ) = (bits s m:ℝ)*Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have ha2 : (a:ℝ) ≤ (a:ℝ)^2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1' (Nat.cast_nonneg a)
  have hstep : (↑(a+1:ℕ):ℝ)^2 ≤ 4*(a:ℝ)^2 := calc
    _ ≤ (2*(a:ℝ))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [ha1']
    _ = _ := by ring
  change A * (↑(a+1:ℕ):ℝ)^2 ≤ _
  calc
    _ ≤ A * (4*(a:ℝ)^2) := mul_le_mul_of_nonneg_left hstep hA
    _ = (4*A)*(a:ℝ)^2 := by ring
    _ ≤ ((δ*Real.log 2)*(a:ℝ))*(a:ℝ)^2 :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ ≤ ((δ*Real.log 2)*(a:ℝ)^2)*(a:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (mul_nonneg hd.le hlog2.le))
        (by positivity)
    _ = (δ*Real.log 2)*(a:ℝ)^4 := by ring
    _ ≤ (δ*Real.log 2)*(bits s m:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (mul_nonneg hd.le hlog2.le)
    _ = _ := by rw [hLogN]; ring

end BPSW.MarginScales

#check @BPSW.MarginScales.eventual
#check @BPSW.MarginScales.decay
#print axioms BPSW.MarginScales.eventual
#print axioms BPSW.MarginScales.decay
