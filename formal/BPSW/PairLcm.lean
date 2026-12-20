import BPSW.SieveDivisor

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairLcm


variable {S : Finset ℕ} {R J u v : ℕ}

theorem range (hr : R^2 ≤ J) (hu : u ∈ Finset.Icc 1 R) (hv : v ∈ Finset.Icc 1 R) :
    u.lcm v ∈ Finset.Ioc 0 J := by
  obtain ⟨hl,hu'⟩ := Finset.mem_Icc.mp hu
  obtain ⟨hl',hv'⟩ := Finset.mem_Icc.mp hv
  refine Finset.mem_Ioc.mpr ⟨Nat.lcm_pos hl hl',?_⟩
  have ht := Nat.lcm_dvd (dvd_mul_right u v) (dvd_mul_left v u)
  rw [sq] at hr
  exact (Nat.le_of_dvd (Nat.mul_pos hl hl') ht).trans ((Nat.mul_le_mul hu' hv').trans hr)

theorem bound (hr : R^2 ≤ J) (hs : S ⊆ Finset.Icc 1 R) :
    (∑ u ∈ S, ∑ v ∈ S, ((u.lcm v:ℕ):ℝ)⁻¹) ≤ (1+Real.log J)^4 := by
  let X := Finset.Ioc 0 J
  let A := X.sigma fun n => n.divisors ×ˢ n.divisors
  let f (t : ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ := ⟨t.1.lcm t.2,t⟩
  have hi : Set.InjOn f (↑(S ×ˢ S) : Set (ℕ × ℕ)) := by
    intro t _ t' _ h
    exact congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => x.2) h
  have ha : (S ×ˢ S).image f ⊆ A := by
    intro a h
    obtain ⟨⟨u,v⟩,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp ht
    have hx := range hr (hs hu) (hs hv)
    have hn := (Finset.mem_Ioc.mp hx).1.ne'
    exact Finset.mem_sigma.mpr ⟨hx,Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left u v,hn⟩,Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right u v,hn⟩⟩⟩
  calc
    _ = ∑ a ∈ (S ×ˢ S).image f, (a.1:ℝ)⁻¹ := by rw [Finset.sum_image hi,Finset.sum_product]
    _ ≤ ∑ a ∈ A, (a.1:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => by positivity
    _ = ∑ n ∈ X, (n:ℝ)⁻¹ * (n.divisors.card:ℝ)^2 := by
      unfold A
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (∑ _ ∈ n.divisors ×ˢ n.divisors, (n : ℝ)⁻¹) = _
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
      ring
    _ ≤ _ := SieveDivisor.bound J

end BPSW.PairLcm

#check @BPSW.PairLcm.range
#check @BPSW.PairLcm.bound
#print axioms BPSW.PairLcm.range
#print axioms BPSW.PairLcm.bound
