import BPSW.WordRange

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.MixFibre

variable {α κ τ : Type*}

/-- All witnesses may be counted. Within one layer the full Cartesian
square is charged to the pair set, including the diagonal. -/
theorem layers (T : Finset α) (I : Finset κ) (V : κ → Finset τ)
    (matchAt : κ → τ → α → Prop) (pairs : κ → Finset (α × α))
    (price limit : κ → ℝ)
    (hw : ∀ j ∈ I, ((V j).card : ℝ) ≤ limit j)
    (hp : ∀ j ∈ I, 0 ≤ price j)
    (hc : ∀ j ∈ I, ((pairs j).card : ℝ) ≤ price j ^ 2)
    (hh : ∀ j ∈ I, ∀ v ∈ V j, ∀ a ∈ T, matchAt j v a → ∀ b ∈ T,
      matchAt j v b → (a,b) ∈ pairs j) :
    ∃ Z : Finset α, (Z.card : ℝ) ≤ ∑ j ∈ I, limit j * price j ∧
      ∀ a ∈ T, a ∉ Z → ∀ j ∈ I, ∀ v ∈ V j, ¬ matchAt j v a := by
  let F (j : κ) (v : τ) := T.filter (matchAt j v)
  let S (j : κ) := (V j).biUnion (F j)
  have bound (j) (hj : j ∈ I) (v) (hv : v ∈ V j) : ((F j v).card : ℝ) ≤ price j := by
    have hs : F j v ×ˢ F j v ⊆ pairs j := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      exact hh j hj v hv a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    have hcard := Finset.card_le_card hs
    rw [Finset.card_product, ← sq] at hcard
    have hsq : ((F j v).card : ℝ) ^ 2 ≤ (pairs j).card := by exact_mod_cast hcard
    exact (Real.le_sqrt_of_sq_le (hsq.trans (hc j hj))).trans_eq (Real.sqrt_sq (hp j hj))
  refine ⟨I.biUnion S,?_,?_⟩
  · calc
      _ ≤ ∑ j ∈ I, ((S j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc
          _ ≤ ∑ v ∈ V j, ((F j v).card : ℝ) := by
            unfold S
            exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ V j, price j := Finset.sum_le_sum (bound j hj)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hw j hj) (hp j hj)
  · intro a ha hn j hj v hv he
    exact hn (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_filter.mpr ⟨ha,he⟩⟩⟩)

private theorem pair_point (t x y : ℂ) (ht : ‖t‖ = 1) (hy : ‖y‖ = 1) :
    ‖x / y - 1‖ ^ 2 ≤ 2 * ‖1 - t*x‖ ^ 2 + 2 * ‖1 - t*y‖ ^ 2 := by
  have hn := norm_ne_zero_iff.mp (by rw [hy]; norm_num : ‖y‖ ≠ 0)
  have he : ‖x / y - 1‖ = ‖t*x - t*y‖ := by
    rw [div_sub_one hn,norm_div,hy,div_one,← mul_sub,norm_mul,ht,one_mul]
  have hh : ‖t*x - t*y‖ ≤ ‖1 - t*x‖ + ‖1 - t*y‖ := by
    rw [norm_sub_rev 1 (t*x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith only [sq_nonneg (‖1 - t*x‖ - ‖1 - t*y‖)]

theorem pair (S : Finset α) (t x y : α → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) {ε : ℝ}
    (hx : (∑ i ∈ S, ‖1 - t i * x i‖ ^ 2) < ε)
    (hy' : (∑ i ∈ S, ‖1 - t i * y i‖ ^ 2) < ε) :
    (∑ i ∈ S, ‖x i / y i - 1‖ ^ 2) < 4 * ε := by
  refine lt_of_le_of_lt (Finset.sum_le_sum (s := S)
    (fun i _ => pair_point (t i) (x i) (y i) (ht i) (hy i))) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hx,hy']

private theorem pow_bound (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖1 - z^m‖ ≤ (m : ℝ) * ‖1-z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    calc
      _ = ‖(1-z) + z * (1-z^m)‖ := by congr 1; ring
      _ ≤ ‖1-z‖ + ‖z * (1-z^m)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hz, one_mul]; exact add_le_add le_rfl ih

open BPSW.MasterRecord BPSW.NegFifteenSupport BPSW.LocalPrescription

variable {d Q R : ℕ} {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

theorem power_gap (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (S : Finset ℕ)
    (u : ℕ → (ZMod d)ˣ) (y : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {δ ε : ℝ} {L H m : ℕ}
    (hg : ∀ (ψ : Ch d) (ν : Ch Q),
      (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i))‖ ^ 2)
        ≤ δ → mass ρ ν ≤ L ∨ H < mass ρ ν)
    (ψ : Ch d) (ν : Ch Q) (χ : Ch R) (hm : orderOf χ = m)
    (hs : (m : ℝ)^2 * ε ≤ δ) (hν : mass ρ ν ≤ H)
    (h : (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < ε) :
    mass ρ (ν ^ m) ≤ L := by
  have hk : χ ^ m = 1 := hm ▸ pow_orderOf_eq_one χ
  have hl : mass ρ (ν ^ m) ≤ mass ρ ν := by
    unfold mass
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [map_pow]
    exact Nat.le_of_dvd (orderOf_pos _) (orderOf_pow_dvd m)
  refine (hg (ψ ^ m) (ν ^ m) ?_).resolve_right (not_lt.mpr (hl.trans hν))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.le (sq_nonneg (m : ℝ))).trans hs)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let z := ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) * χ (Additive.ofMul (r i))
  have hz : ‖z‖ = 1 := by simp [z,AddChar.norm_apply]
  have he := pow_le_pow_left₀ (norm_nonneg _) (pow_bound z hz m) 2
  simpa only [z,mul_pow,← AddChar.pow_apply,hk,AddChar.one_apply,mul_one] using he

end BPSW.MixFibre

#check @BPSW.MixFibre.layers
#check @BPSW.MixFibre.pair
#check @BPSW.MixFibre.power_gap
#print axioms BPSW.MixFibre.layers
#print axioms BPSW.MixFibre.pair
#print axioms BPSW.MixFibre.power_gap
