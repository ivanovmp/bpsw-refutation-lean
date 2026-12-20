import BPSW.MinorStrip

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorLongStrip

open MinorAxis (mid)

def mask {α : Type*} (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop) (x : ℝ) : Prop :=
  ∀ a ∈ W, 1 ≤ x*τ a+ε a ∧ x*τ a+ε a ≤ 16 ∧
    b a < x*τ a+ε a ∧ x*τ a+ε a ≤ c a ∧ G a

theorem interval {α : Type*} (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) :
    MinorHull.interval (mask W τ ε b c G) := by
  intro x y z hxy hyz hx hz a ha
  obtain ⟨hx₁, _, hxb, _, hg⟩ := hx a ha
  obtain ⟨_, hz₁, _, hzc, _⟩ := hz a ha
  have hτ' : 0 ≤ τ a := (by norm_num : (0:ℝ) ≤ 1/2).trans (hτ a ha hg)
  have hmon : Monotone (fun x : ℝ => x*τ a+ε a) := by
    intro u v huv
    exact add_le_add_left (mul_le_mul_of_nonneg_right huv hτ') _
  exact ⟨hx₁.trans (hmon hxy), (hmon hyz).trans hz₁,
    hxb.trans_le (hmon hxy), (hmon hyz).trans hzc, hg⟩

/-- Each of the four comparisons per constraint can change only near
its threshold, costing at most six midpoints. -/
theorem bound {α : Type*} (R : ℕ) (hR : 0 < R) (W : Finset α)
    (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) (hε : ∀ a ∈ W, |ε a| ≤ 1/(R:ℝ)) :
    |(((Finset.Ico R (16*R)).filter (fun i => mask W τ ε b c G (mid R i))).card:ℝ) -
      (((Finset.Ico R (16*R)).filter (fun i => mask W τ (fun _ => 0) b c G (mid R i))).card:ℝ)| ≤
      24*(W.card:ℝ) := by
  let I := Finset.Ico R (16*R)
  let A := I.filter (fun i => mask W τ ε b c G (mid R i))
  let B := I.filter (fun i => mask W τ (fun _ => 0) b c G (mid R i))
  let strip (a : α) (t : ℝ) :=
    I.filter (fun i : ℕ => G a ∧ |mid R i*τ a-t| ≤ 1/(R:ℝ))
  let fee (a : α) := strip a 1 ∪ strip a 16 ∪ strip a (b a) ∪ strip a (c a)
  let D := W.biUnion fee
  have hstrip (a : α) (ha : a ∈ W) (t : ℝ) : (strip a t).card ≤ 6 := by
    by_cases hg : G a
    · simpa only [strip, I, hg, true_and] using MinorStrip.count R hR (τ a) t (hτ a ha hg)
    · simp [strip, hg]
  have hfee (a : α) (ha : a ∈ W) : (fee a).card ≤ 24 := by
    dsimp only [fee]
    have h₁ := Finset.card_union_le (strip a 1) (strip a 16)
    have h₂ := Finset.card_union_le (strip a 1 ∪ strip a 16) (strip a (b a))
    have h₃ := Finset.card_union_le (strip a 1 ∪ strip a 16 ∪ strip a (b a)) (strip a (c a))
    have hb₁ := hstrip a ha 1
    have hb₂ := hstrip a ha 16
    have hb₃ := hstrip a ha (b a)
    have hb₄ := hstrip a ha (c a)
    omega
  have hD : D.card ≤ 24*W.card := calc
    _ ≤ ∑ a ∈ W, (fee a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W, 24 := Finset.sum_le_sum hfee
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_comm _ _
  have stable (i : ℕ) (hi : i ∈ I) (hiD : i ∉ D) (hg : ∀ a ∈ W, G a) :
      mask W τ (fun _ => 0) b c G (mid R i) ↔ mask W τ ε b c G (mid R i) := by
    simp only [mask, add_zero]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    let y := mid R i*τ a
    have hδ : |-ε a| ≤ 1/(R:ℝ) := by simpa only [abs_neg] using hε a ha
    have noStrip (t : ℝ) (ht : strip a t ⊆ fee a) : ¬ |y-t| ≤ 1/(R:ℝ) := by
      intro hh
      exact hiD (Finset.mem_biUnion.mpr ⟨a, ha, ht (Finset.mem_filter.mpr ⟨hi, hg a ha, hh⟩)⟩)
    have h1 : (1 ≤ y ↔ 1 ≤ y+ε a) := by
      by_contra hn
      exact noStrip 1 (fun _ hi' => Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi')))
        (MinorStrip.ge_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have hb : (b a < y ↔ b a < y+ε a) := by
      by_contra hn
      exact noStrip (b a) (fun _ hi' => Finset.mem_union_left _ (Finset.mem_union_right _ hi'))
        (MinorStrip.lt_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have upper (t : ℝ) (ht : strip a t ⊆ fee a) : (y ≤ t ↔ y+ε a ≤ t) := by
      by_contra hn
      exact noStrip t ht (MinorStrip.le_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have h16 := upper 16 (fun _ hi' => Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hi')))
    have hc := upper (c a) (fun _ hi' => Finset.mem_union_right _ hi')
    exact and_congr h1 (and_congr h16 (and_congr hb (and_congr hc Iff.rfl)))
  have hab : A ⊆ B ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · obtain ⟨hiI, hiA⟩ := Finset.mem_filter.mp hi
      have hiB := (stable i hiI hiD (fun a ha => (hiA a ha).2.2.2.2)).mpr hiA
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hiB⟩)
  have hba : B ⊆ A ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · obtain ⟨hiI, hiB⟩ := Finset.mem_filter.mp hi
      have hiA := (stable i hiI hiD (fun a ha => (hiB a ha).2.2.2.2)).mp hiB
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hiA⟩)
  have hab' : (A.card:ℝ) ≤ (B.card:ℝ)+D.card := by
    exact_mod_cast (Finset.card_le_card hab).trans (Finset.card_union_le B D)
  have hba' : (B.card:ℝ) ≤ (A.card:ℝ)+D.card := by
    exact_mod_cast (Finset.card_le_card hba).trans (Finset.card_union_le A D)
  have hD' : (D.card:ℝ) ≤ 24*(W.card:ℝ) := by exact_mod_cast hD
  change |(A.card:ℝ)-(B.card:ℝ)| ≤ 24*(W.card:ℝ)
  exact abs_le.mpr ⟨by linarith only [hba', hD'], by linarith only [hab', hD']⟩

end BPSW.MinorLongStrip

#check @BPSW.MinorLongStrip.interval
#check @BPSW.MinorLongStrip.bound
#print axioms BPSW.MinorLongStrip.interval
#print axioms BPSW.MinorLongStrip.bound
