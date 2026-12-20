import BPSW.SieveConvolution

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive
open BPSW.SieveConvolution BPSW.SieveBands

namespace BPSW.SieveTypeOne

variable {a b Y Y₀ F D m U : ℕ} {i : Packet} {except : Packet → Prop} {x y : AF} {L M : ℝ}

private theorem inner (hi : i ∈ packets D F except) (hm : 0 < m)
    (hy : ∀ n : ℕ, 0 < n → n ≤ Y → 0 ≤ y n ∧ y n ≤ L)
    (hl : ∀ u v : ℕ, 0 < u → u ≤ v → v ≤ Y → y u ≤ y v)
    (hL : 0 ≤ L) (hp : 0 < Y₀) (ha : Y₀ ≤ a) (hb : b ≤ Y) :
    ‖∑ n ∈ Finset.Ioc (a/m) (b/m), weight (coeff y) i n‖ ≤
      L * ((m:ℝ) / Y₀ * (2*F)) := by
  let f (n : ℕ) := (↑((n:ℝ)⁻¹) : ℂ) * i.2 (n : ZMod i.1)
  have he (n : ℕ) : weight (coeff y) i n = (y n : ℂ) * f n := by
    unfold f weight coeff
    ring
  simp_rw [he]
  refine SieveInterval.single f (fun n => y n) (by positivity) hL ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp hn
    exact hy n (Nat.zero_le _ |>.trans_lt hl') (hu.trans ((Nat.div_le_self _ _).trans hb))
  · intro u v z hu huv _ hz
    exact (min_le_left _ _).trans (hl u v (Nat.zero_le _ |>.trans_lt hu) huv (by
      have hh := Nat.div_le_self b m
      omega))
  · intro u v hu _ _
    refine SieveInterval.reciprocal (fun n => i.2 (n : ZMod i.1))
      (SievePairs.single hi) (by positivity) (by positivity) ?_
    intro n hn
    have hh := hu.trans_lt (Finset.mem_Ioc.mp hn).1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (Nat.zero_le _).trans_lt hh)
    have hmn := ha.trans ((Nat.div_lt_iff_lt_mul hm).mp hh).le
    rw [← one_div,div_le_div_iff₀ hn0 (by positivity : 0 < (Y₀:ℝ)),one_mul,mul_comm]
    exact_mod_cast hmn

private theorem row (i : Packet) (hm : 0 < m) (hb : b ≤ Y) (a : ℕ) (x y : AF) :
    (∑ n ∈ Finset.Ioc 0 Y, if m*n ∈ Finset.Ioc a b then
      weight (coeff x) i m * weight (coeff y) i n else 0) =
    weight (coeff x) i m * ∑ n ∈ Finset.Ioc (a/m) (b/m), weight (coeff y) i n := by
  have he : (Finset.Ioc 0 Y).filter (fun n => m*n ∈ Finset.Ioc a b) =
      Finset.Ioc (a/m) (b/m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc,Nat.div_lt_iff_lt_mul hm,
      Nat.le_div_iff_mul_le hm, Nat.mul_comm n m]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_,?_⟩,h⟩⟩
    · by_contra! h0
      have := h.1
      rw [show n = 0 by omega, mul_zero] at this
      omega
    · exact (Nat.le_mul_of_pos_left n hm).trans (h.2.trans hb)
  rw [← Finset.sum_filter, he, Finset.mul_sum]

theorem single (hi : i ∈ packets D F except) (hx : ∀ n : ℕ, 0 < n → n ≤ U → |x n| ≤ M)
    (hz : ∀ n : ℕ, U < n → x n = 0)
    (hy : ∀ n : ℕ, 0 < n → n ≤ Y → 0 ≤ y n ∧ y n ≤ L)
    (hl : ∀ u v : ℕ, 0 < u → u ≤ v → v ≤ Y → y u ≤ y v)
    (hL : 0 ≤ L) (hp : 0 < Y₀) (ha : Y₀ ≤ a) (hb : b ≤ Y) (hu : U ≤ Y) :
    ‖raw (x*y) a b i‖ ≤ (U:ℝ) * (M * L * (2*F) / Y₀) := by
  rw [expand x y i hb]
  unfold window
  have hs : Finset.Ioc 0 U ⊆ Finset.Ioc 0 Y :=
    fun m hm => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2.trans hu⟩
  rw [← Finset.sum_subset hs (by
    intro m hm hn
    have hh : U < m := lt_of_not_ge fun h =>
      hn (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,h⟩)
    simp [weight,coeff,hz m hh])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.Ioc 0 U, M * L * (2*F) / Y₀ := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hlm,hum⟩ := Finset.mem_Ioc.mp hm
      rw [row i hlm hb, norm_mul]
      have hxm : ‖weight (coeff x) i m‖ ≤ (m:ℝ)⁻¹ * M := by
        unfold weight coeff
        rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (by positivity) (i.2.norm_le_one _)).trans
          (mul_le_mul_of_nonneg_left (hx m hlm hum) (by positivity))
      have hmp : 0 ≤ M := (abs_nonneg _).trans (hx m hlm hum)
      refine (mul_le_mul hxm (inner hi hlm hy hl hL hp ha hb)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      have hm0 : (m:ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by simp [Nat.card_Ioc]

end BPSW.SieveTypeOne

#check @BPSW.SieveTypeOne.single
#print axioms BPSW.SieveTypeOne.single
