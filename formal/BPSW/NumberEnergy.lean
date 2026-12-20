import BPSW.NumberPop

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberEnergy

noncomputable def C (s d R : ℕ) : ℝ :=
  16 * (2 + (4*(R : ℝ)*P s)^2 * (24*(G d)^2+24) * Real.exp 16)

theorem positive (s d R : ℕ) : 0 < C s d R := by
  unfold C
  positivity

theorem energy {s d R : ℕ} (p : Parameters s d) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      PrimePair.upper (X s m+1) (width d) (Z s d m) (W s m) (bits s m) (N s R m)
        (1/((W s m : ℝ)*B s m)) ((W s m : ℝ)/T s m) (W s m) ≤
          (C s d R /16)*(N s R m : ℝ)^2 := by
  filter_upwards [NumberFloor.sizes p hR,
    NumberFloor.growth p (8*(R : ℝ)*(width d : ℝ)^2) 2, NumberFloor.growth p 4 2,
    eventually_ge_atTop 1] with m hsize hg h4 hm
  obtain ⟨hn, hsize, _⟩ := hsize
  obtain ⟨hw, hell, _, hWX⟩ := initial p hm
  obtain ⟨hlog, hfee, hzband⟩ := NumberFloor.price p hm
  let x : ℝ := X s m
  let x' : ℝ := ↑(X s m+1 : ℕ)
  let w : ℝ := W s m
  let b : ℝ := B s m
  let t : ℝ := T s m
  let l : ℝ := bits s m
  let n : ℝ := N s R m
  let D : ℝ := width d
  let f : ℝ := PrimeCharge.fee (X s m+1) (W s m)
  let g : ℝ := l * (7056 / Real.log (Z s d m))
  have hl : 0 < l := Nat.cast_pos.mpr (by omega)
  have hw₀ : 0 < w := Nat.cast_pos.mpr (by omega)
  have hb₀ : 0 < b := by dsimp [b, B]; positivity
  have ht₀ : 0 < t := by dsimp [t, T]; positivity
  have hn₀ : 0 ≤ n := (Nat.cast_pos.mpr hn : (0 : ℝ) < N s R m).le
  have hx₀ : 0 ≤ x := Nat.cast_nonneg _
  have hx'₀ : 0 ≤ x' := Nat.cast_nonneg _
  have hR₀ : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hP₀ : 0 ≤ P s := by unfold P; positivity
  have hX : x' ≤ 2*x := by
    have hh : (1 : ℝ) ≤ (X s m : ℝ) := by exact_mod_cast hw.le.trans hWX
    dsimp [x', x]
    push_cast
    linarith
  have hlog' : Real.log x' ≤ 2*l := by
    change 1 + Real.log x' ≤ 2*l at hlog
    linarith
  have hg' : 8*(R : ℝ)*D^2*l^2 ≤ w := hg
  have hwt : w^2 ≤ t := by
    have hNat : W s m^2 ≤ T s m := by
      rw [(powers s m).2.2]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    dsimp [w, t]
    exact_mod_cast hNat
  have hroom : w^2*b ≤ x := by
    dsimp [w, b, x]
    exact_mod_cast NumberPop.room p hm
  have hscale : 0 < 2*(R : ℝ)*l := mul_pos (mul_pos (by norm_num) hR₀) hl
  have hsize' : x ≤ (2*(R : ℝ)*l)*n := hsize
  have ha : D^2 * Real.log x' / (1/(w*b)) ≤ n := by
    apply le_of_mul_le_mul_left _ hscale
    rw [div_div_eq_mul_div, div_one]
    calc
      _ ≤ (2*(R : ℝ)*l) * ((D^2*(2*l))*(w*b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)) (mul_nonneg hw₀.le hb₀.le)) hscale.le
      _ = (4*(R : ℝ)*D^2*l^2)*(w*b) := by ring
      _ ≤ w*(w*b) := mul_le_mul_of_nonneg_right
        (le_trans (by linarith only [show 0 ≤ (R : ℝ)*D^2*l^2 by positivity]) hg')
        (mul_nonneg hw₀.le hb₀.le)
      _ = w^2*b := by ring
      _ ≤ x := hroom
      _ ≤ _ := hsize'
  have hc : x'*(D^2 * Real.log x')*(w/t) ≤ n := by
    have hratio : ((8*(R : ℝ)*D^2*l^2)*w)/t ≤ 1 := by
      apply (div_le_iff₀ ht₀).mpr
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hg' hw₀.le).trans (by simpa only [pow_two] using hwt)
    apply le_of_mul_le_mul_left _ hscale
    calc
      _ ≤ (2*(R : ℝ)*l) * ((2*x)*(D^2*(2*l))*(w/t)) := by
        apply mul_le_mul_of_nonneg_left _ hscale.le
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hw₀.le ht₀.le)
        calc
          _ ≤ x'*(D^2*(2*l)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)) hx'₀
          _ ≤ _ := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = x * (((8*(R : ℝ)*D^2*l^2)*w)/t) := by ring
      _ ≤ x := mul_le_of_le_one_right hx₀ hratio
      _ ≤ _ := hsize'
  have hf₀ : 0 ≤ f := by
    have h := Real.log_pos (by exact_mod_cast hw : (1 : ℝ) < W s m)
    dsimp [f, PrimeCharge.fee]
    exact div_nonneg (by positivity) h.le
  have hf : f ≤ 2*(R : ℝ)*P s*n := by
    calc
      _ ≤ P s*x/l := hfee
      _ ≤ P s*((2*(R : ℝ)*l)*n)/l :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' hP₀) hl.le
      _ = _ := by
        field_simp [hl.ne']
  have hg₀ : 0 ≤ g := by
    have hZ : 1 < Z s d m := by
      have hh := (NumberBase.compare p hm).1
      have hW : W s m ≤ W s m^2 := Nat.le_self_pow (by decide) _
      omega
    have h := Real.log_pos (by exact_mod_cast hZ : (1 : ℝ) < Z s d m)
    dsimp [g]
    exact mul_nonneg hl.le (div_nonneg (by norm_num) h.le)
  have hgb : g ≤ G d := by
    change 1+g ≤ G d at hzband
    linarith
  have hlog₀ : 0 ≤ 1 + Real.log x' := by
    have hx'₁ : 1 ≤ x' := by
      dsimp [x']
      exact_mod_cast (show 1 ≤ X s m+1 by omega)
    linarith [Real.log_nonneg hx'₁]
  have hlogSq : (1+Real.log x')^2/w ≤ 1 := by
    change 1 + Real.log x' ≤ 2*l at hlog
    have hh := pow_le_pow_left₀ hlog₀ hlog 2
    exact (div_le_iff₀ hw₀).mpr (by
      rw [one_mul]
      change 4*l^2 ≤ w at h4
      linarith only [hh, h4])
  have hbracket : 24*g^2 + 24*(1 + Real.log x')^2/w ≤ 24*(G d)^2 + 24 := by
    have hh := pow_le_pow_left₀ hg₀ hgb 2
    rw [mul_div_assoc]
    linarith only [hh, hlogSq]
  have hfSq : (2*f)^2 ≤ (4*(R : ℝ)*P s*n)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) hf₀)
    linarith only [hf]
  change n * (D^2 * Real.log x' / (1/(w*b)) + x'*(D^2 * Real.log x')*(w/t)) +
        ((2*f)^2 * (24*g^2 + 24*(1 + Real.log x')^2/w)) * Real.exp 16 ≤ _
  calc
    _ ≤ n*(n+n) + ((4*(R : ℝ)*P s*n)^2 * (24*(G d)^2+24)) * Real.exp 16 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hc) hn₀) ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hfSq hbracket (by positivity) (sq_nonneg _)
    _ = _ := by
      change _ = (C s d R / 16) * n^2
      unfold C
      ring

end BPSW.NumberEnergy

#check @BPSW.NumberEnergy.positive
#check @BPSW.NumberEnergy.energy
#print axioms BPSW.NumberEnergy.positive
#print axioms BPSW.NumberEnergy.energy
