import BPSW.SieveSpectral

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SievePrimitive BPSW.SieveFourier BPSW.SieveBound

namespace BPSW.SieveProject

/-- A representation of the actual weighted count by a union
of h quotient classes. Only the raw weight w enters the character sum. -/
def Projects (T : Finset ℕ) (w : ℕ → ℝ) (M h : ℕ) (except : Packet → Prop)
    (δ v : ℝ) : Prop :=
  ∃ (V : Type) (_ : CommGroup V) (_ : Fintype V)
      (π : (ZMod M)ˣ →* V) (b : ℕ → V) (C : Finset V),
    Function.Surjective π ∧
    (∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a) ∧
    (∀ χ, except (key π χ) → target C χ = 0) ∧ C.card = h ∧
    Fintype.card V * δ = (C.card : ℝ) ∧ count T w b C = v

variable {T : Finset ℕ} {w : ℕ → ℝ} {M h : ℕ} {except : Packet → Prop} {δ v e : ℝ}
    {I : Finset Packet} {u : Packet → ℝ}

theorem error [NeZero M] (hp : Projects T w M h except δ v)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (hf : Upper T w M I u e except) :
    |v - δ * (∑ i ∈ T, w i)| ≤ δ * fee I u M + h * e := by
  obtain ⟨V,hV,hfV,π,b,C,hs,hb,hz,rfl,hd,rfl⟩ := hp
  exact estimate π I u hs hu he T w b C hb except hz hf hd

theorem upper [NeZero M] (hw : ∀ a ∈ T, 0 ≤ w a) (hd : 0 ≤ δ)
    (hp : v = 0 ∨ ∃ α, α ≤ δ ∧ Projects T w M h except α v)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (hf : Upper T w M I u e except) :
    v ≤ δ * ((∑ i ∈ T, w i) + fee I u M) + h * e := by
  have hn := add_nonneg (Finset.sum_nonneg hw) (show 0 ≤ fee I u M from
    Finset.sum_nonneg fun _ hi => hu _ (Finset.mem_filter.mp hi).1)
  rcases hp with rfl | ⟨α,ha,hp⟩
  · exact add_nonneg (mul_nonneg hd hn) (by positivity)
  have hh := (abs_le.mp (error hp hu he hf)).2
  exact le_trans (by linarith only [hh] :
    v ≤ α * ((∑ i ∈ T, w i) + fee I u M) + h * e)
    (add_le_add (mul_le_mul_of_nonneg_right ha hn) le_rfl)

end BPSW.SieveProject

#check @BPSW.SieveProject.error
#check @BPSW.SieveProject.upper
#print axioms BPSW.SieveProject.error
#print axioms BPSW.SieveProject.upper
