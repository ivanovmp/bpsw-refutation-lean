import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical

namespace BPSW.SieveDivisor

private abbrev DivisorPair := Σ _ : ℕ, ℕ × ℕ
private abbrev Quadruple := ℕ × ℕ × ℕ × ℕ

private def encode (a : DivisorPair) : Quadruple :=
  let d := a.2.1
  let e := a.2.2
  let g := d.gcd e
  (g, d / g, e / g, a.1 / d.lcm e)

private def quadProduct (v : Quadruple) : ℕ :=
  v.1 * (v.2.1 * (v.2.2.1 * v.2.2.2))

private theorem encode_product {n d e : ℕ} (hn : 0 < n) (hd : d ∣ n) (he : e ∣ n) :
    quadProduct (encode ⟨n, d, e⟩) = n := by
  let g := d.gcd e
  let m := d.lcm e
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d e) (Nat.pos_of_dvd_of_pos hd hn)
  have hdg : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have heg : g * (e / g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hgm : g * (d / g * (e / g)) = m := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = (g * (d / g)) * (g * (e / g)) := by ac_rfl
      _ = d * e := by rw [hdg, heg]
      _ = g * m := (Nat.gcd_mul_lcm d e).symm
  change g * (d / g * (e / g * (n / m))) = n
  rw [← Nat.mul_assoc (d / g), ← Nat.mul_assoc g, hgm, Nat.mul_div_cancel' (Nat.lcm_dvd hd he)]

private theorem quad_mem {Y : ℕ} (v : Quadruple) (hv : quadProduct v ∈ Finset.Ioc 0 Y) :
    v ∈ (Finset.Ioc 0 Y) ×ˢ ((Finset.Ioc 0 Y) ×ˢ ((Finset.Ioc 0 Y) ×ˢ (Finset.Ioc 0 Y))) := by
  rcases v with ⟨a, b, c, d⟩
  have h (x : ℕ) (hx : x ∣ a * (b * (c * d))) : x ∈ Finset.Ioc 0 Y := by
    obtain ⟨hp, hY⟩ := Finset.mem_Ioc.mp hv
    exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hx hp, (Nat.le_of_dvd hp hx).trans hY⟩
  simp only [Finset.mem_product]
  exact ⟨h a ⟨b * (c * d), rfl⟩, h b ⟨a * (c * d), by ac_rfl⟩,
    h c ⟨a * (b * d), by ac_rfl⟩, h d ⟨a * (b * c), by ac_rfl⟩⟩

/-- The second divisor moment with reciprocal weights is bounded
by the fourth power of the logarithmic harmonic bound. -/
theorem bound (Y : ℕ) :
    (∑ n ∈ Finset.Ioc 0 Y, (n : ℝ)⁻¹ * (n.divisors.card : ℝ)^2) ≤ (1 + Real.log Y)^4 := by
  let X := Finset.Ioc 0 Y
  let A := X.sigma fun n => n.divisors ×ˢ n.divisors
  let Q := X ×ˢ (X ×ˢ (X ×ˢ X))
  have hPair (a : DivisorPair) (ha : a ∈ A) : a.1 ∈ X ∧ a.2.1 ∣ a.1 ∧ a.2.2 ∣ a.1 := by
    obtain ⟨hn, hd⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hd
    exact ⟨hn, Nat.dvd_of_mem_divisors hd, Nat.dvd_of_mem_divisors he⟩
  have hprod (a : DivisorPair) (ha : a ∈ A) : quadProduct (encode a) = a.1 := by
    obtain ⟨hn, hd, he⟩ := hPair a ha
    exact encode_product (Finset.mem_Ioc.mp hn).1 hd he
  let decode (v : Quadruple) : DivisorPair :=
    ⟨quadProduct v, v.1 * v.2.1, v.1 * v.2.2.1⟩
  have hDecode (a : DivisorPair) (ha : a ∈ A) : decode (encode a) = a := by
    rcases a with ⟨n, d, e⟩
    change (⟨quadProduct (encode ⟨n, d, e⟩), d.gcd e * (d / d.gcd e),
      d.gcd e * (e / d.gcd e)⟩ : DivisorPair) = ⟨n, d, e⟩
    rw [hprod _ ha, Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
  have hinj : Set.InjOn encode A := by
    intro a ha b hb he
    exact (hDecode a ha).symm.trans ((congrArg decode he).trans (hDecode b hb))
  have hsub : A.image encode ⊆ Q := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    apply quad_mem
    rw [hprod a ha]
    exact (hPair a ha).1
  have hHarmonic : (∑ i ∈ X, (i : ℝ)⁻¹) = (harmonic Y : ℝ) := by
    have hX : X = Finset.Icc 1 Y := by
      ext i
      simp only [X, Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
    rw [hX, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  change (∑ n ∈ X, (n : ℝ)⁻¹ * (n.divisors.card : ℝ)^2) ≤ _
  calc
    _ = ∑ a ∈ A, (a.1 : ℝ)⁻¹ := by
      dsimp only [A]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      change (n : ℝ)⁻¹ * (n.divisors.card : ℝ)^2 =
        ∑ _ ∈ n.divisors ×ˢ n.divisors, (n : ℝ)⁻¹
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      ring
    _ = ∑ v ∈ A.image encode, (quadProduct v : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun a ha => by rw [hprod a ha]
    _ ≤ ∑ v ∈ Q, (quadProduct v : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ i ∈ X, (i : ℝ)⁻¹)^4 := by
      have hinv (a b : ℝ) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [mul_inv_rev, mul_comm]
      simp only [Q, Finset.sum_product, quadProduct, Nat.cast_mul, hinv, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ (1 + Real.log Y)^4 := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      rw [hHarmonic]
      exact harmonic_le_one_add_log Y

end BPSW.SieveDivisor

#check @BPSW.SieveDivisor.bound
#print axioms BPSW.SieveDivisor.bound
