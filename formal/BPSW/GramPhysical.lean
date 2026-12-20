import BPSW.GramStripRow
import BPSW.GramScalar
import BPSW.GramPhysicalAxis
import BPSW.GramPhysicalSpan

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramPhysical


open MinorLine GramBasis GramStrip MinorMidpoint MinorCase MinorTarget
open MinorEdgeSpacing (height)
open scoped ComplexConjugate
variable {d : Data} {t : Point} {E : Finset Vec} {Δ : ℕ}

structure Valid (d : Data) (t : Point) (E : Finset Vec) (Δ : ℕ) : Prop where
  big : 2^d.i ≤ Δ
  dvd : ∀ x ∈ E, ∀ z ∈ E, (Δ:ℤ) ∣ det x z
  actual : ∀ x ∈ E, ∃ (X : MinorArray.Arr d.I d.P (width d.b+1))
    (q : MinorArray.Pick d.I (width d.b+1)),
    (X,x) ∈ space d t ∧ Δ = MinorArray.total (MinorMenu.drop X q)

noncomputable def setup (h : Valid d t E Δ) : Base where
  E := E
  Δ := Δ
  Y := 2^d.y
  Z := Z d
  H := height d t
  hΔ := (by positivity : 0 < (2:ℕ)^d.i).trans_le h.big
  linear := by
    intro u v i j
    simp only [height,MinorDirection.L,MinorCompanion.tau,point]
    push_cast
    ring
  clip := by
    intro x hx
    obtain ⟨X,q,hx',_⟩ := h.actual x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).1).2
  short := by
    intro x hx
    obtain ⟨X,q,hx',_⟩ := h.actual x hx
    exact MinorEdgeSpacing.short hx'
  dvd := h.dvd

noncomputable def rate (d : Data) := 2^15*(↑(2^d.y:ℕ):ℝ)^2/(d.b:ℝ)^63

noncomputable def wave {G : ℕ} [NeZero G] (Δ Y : ℕ) (ξ : ZMod G) (x z : Vec) :=
  if |num Δ x z| ≤ (Y:ℤ) then GramProgression.phase ξ (num Δ x z) else 0

theorem row (ht : t ∈ grid (res d)) (h : Valid d t E Δ)
    (ξ : ZMod (ArcTask.modulus d.b)) (hξ : ξ ∉ MinorKernel.U d.b (2^d.y))
    (x : Vec) (hx : x ∈ E) :
    (∑ y ∈ E, ‖GramSlicePhase.corr (setup h) ξ x y‖) ≤ rate d := by
  obtain ⟨m,hm,hm',hs⟩ := GramGridSize.minor_arc d ξ hξ
  obtain ⟨X,q,hx',hΔ⟩ := h.actual x hx
  obtain ⟨a,α,ha,hu,hlo,hhi,hw,ht'⟩ :=
    GramPhysicalAxis.exists_axis ht hx' q (setup h) hΔ rfl rfl hx
  have hb : 1 ≤ d.b := (by decide : 1 ≤ 2^28).trans d.hb
  have h1 : 1 ≤ d.b^64 := one_le_pow₀ hb
  have h2 : (d.b:ℝ)^64 ≤ m := by exact_mod_cast hm.le
  have h3 : (m:ℝ)*(d.b:ℝ)^64 ≤ (↑(2^d.y:ℕ):ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < d.b^64)).mp hm'
  exact GramStripRow.row (ξ:=ξ) (m:=m) (N:=(d.b:ℝ)) a (x:=x) hx ha hu (by exact_mod_cast hb) hlo hhi hw ht'
    (fun _ hz => GramPhysicalSpan.bound ht (setup h) h.big rfl rfl rfl hx hz)
    hs (show 2 ≤ m by omega) h2 h3 (GramGridSize.log_bound d hm hm')

theorem bound (ht : t ∈ grid (res d)) (h : Valid d t E Δ)
    (ξ : ZMod (ArcTask.modulus d.b)) (hξ : ξ ∉ MinorKernel.U d.b (2^d.y))
    (u v : Vec → ℂ) :
    ‖∑ x ∈ E, ∑ y ∈ E, conj (u x)*wave Δ (2^d.y) ξ x y*v y‖^2 ≤
      rate d*(∑ x ∈ E, ‖u x‖^2)*(∑ y ∈ E, ‖v y‖^2) := by
  have he : wave Δ (2^d.y) ξ = GramSlicePhase.K (setup h) ξ := by
    funext x z
    unfold wave GramSlicePhase.K
    by_cases hz : |num Δ x z| ≤ (↑(2^d.y:ℕ):ℤ)
    · rw [if_pos hz,if_pos (show GramCuts.close (setup h) x z from hz)]; rfl
    · rw [if_neg hz,if_neg (show ¬GramCuts.close (setup h) x z from hz)]
  rw [he]
  exact GramScalar.bound E (cols (setup h)) (extend (setup h))
    (GramSlicePhase.K (setup h) ξ) (row ht h ξ hξ) u v

end BPSW.GramPhysical

#check @BPSW.GramPhysical.row
#check @BPSW.GramPhysical.bound
#print axioms BPSW.GramPhysical.row
#print axioms BPSW.GramPhysical.bound
