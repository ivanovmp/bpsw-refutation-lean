import BPSW.SievePrimitive

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveFourier BPSW.SievePrimitive

namespace BPSW.SieveBound

variable {V : Type*} [CommGroup V] [Fintype V] {M : ℕ}

noncomputable def fee (I : Finset Packet) (u : Packet → ℝ) (M : ℕ) :=
  ∑ i ∈ I.filter (fun i => i.1 ∣ M), u i

noncomputable def charge (I : Finset Packet) (u : Packet → ℝ) (i : Packet) :=
  if i ∈ I then u i else 0

variable (π : (ZMod M)ˣ →* V) (I : Finset Packet) (u : Packet → ℝ)

theorem aggregate (hs : Function.Surjective π) (hu : ∀ i ∈ I, 0 ≤ u i)
    {e : ℝ} (he : 0 ≤ e) :
    (∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, (charge I u (key π χ) + e)) ≤
      fee I u M + Fintype.card V * e := by
  let A := (Finset.univ : Finset (Dual V)).erase 1
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ he)
  · unfold fee charge
    rw [← Finset.sum_filter,← Finset.sum_image (injective π hs).injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨χ,hχ,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hχ).2,
        (lift π χ).conductor_dvd_level⟩
    · exact fun _ h _ => hu _ (Finset.mem_filter.mp h).1
  · have hh := Finset.card_le_univ A
    change A.card ≤ Fintype.card (AddChar (Additive V) ℂ) at hh
    rw [AddChar.card_eq,Fintype.card_congr (Additive.ofMul : V ≃ Additive V).symm] at hh
    exact_mod_cast hh

/-- Nonprincipal low and intermediate characters are counted at most once.
The remaining cap e is paid per permitted point, not per character. -/
theorem estimate [NeZero M] (hs : Function.Surjective π) (hu : ∀ i ∈ I, 0 ≤ u i)
    {e : ℝ} (he : 0 ≤ e) (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ → V) (C : Finset V)
    (hb : ∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a)
    (except : Packet → Prop)
    (hz : ∀ χ, except (key π χ) → target C χ = 0)
    (h : ∀ i : Packet, 1 < i.1 → i.1 ∣ M → i.2.IsPrimitive → ¬except i →
      ‖SievePrimitive.sum T w i‖ ≤ charge I u i + e)
    {δ : ℝ} (hd : Fintype.card V * δ = (C.card : ℝ)) :
    |count T w b C - δ * (∑ i ∈ T, w i)| ≤ δ * fee I u M + C.card * e := by
  have hp : 0 < (Fintype.card V : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,← mul_assoc,hd]
  have hc : (Fintype.card V : ℝ) * (δ * fee I u M + C.card * e) =
      C.card * (fee I u M + Fintype.card V * e) := by rw [← hd]; ring
  rw [hc]
  refine le_trans (discrepancy T w b C (fun χ => charge I u (key π χ) + e) ?_ ?_)
    (mul_le_mul_of_nonneg_left (aggregate π I u hs hu he) (Nat.cast_nonneg _))
  · intro χ _
    refine add_nonneg ?_ he
    unfold charge
    split
    · exact hu _ ‹_›
    · exact le_rfl
  · intro χ hn hne
    obtain ⟨hl,hdv,hi⟩ := valid π hs χ hn
    rw [eq_sum π T w b hb]
    exact h _ hl hdv hi (fun hh => hne (hz χ hh))

end BPSW.SieveBound

#check @BPSW.SieveBound.aggregate
#check @BPSW.SieveBound.estimate
#print axioms BPSW.SieveBound.aggregate
#print axioms BPSW.SieveBound.estimate
