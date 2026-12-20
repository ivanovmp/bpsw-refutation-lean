import BPSW.PrimitivePower
import BPSW.TestBands

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestBands Real

namespace BPSW.TestSpectrum

variable {ι β : Type*} [Fintype ι]

/-- The extra coordinates in M can include independent point coins. -/
structure Labels (M : Finset β) where
  S : Finset ℕ
  prime : Primes S
  tag : ℕ → β
  r : β → ℕ
  left : Function.LeftInverse r tag
  mem : ∀ p ∈ S, tag p ∈ M

variable {M : Finset β}

noncomputable def support (l : Labels M) (m : ℕ) := m.primeFactors.image l.tag

theorem support_eq (l : Labels M) (T : Finset ℕ) (ht : T ⊆ l.S) :
    support l (modulus T) = T.image l.tag := by
  have he : (modulus T).primeFactors = T := Nat.primeFactors_prod fun p hp => l.prime p (ht hp)
  rw [support, he]

structure Window (x : ℕ) where
  F : ℝ
  j : ℕ
  pos : 0 < j
  one : 1 ≤ F
  lower : 100 * log 2 ≤ log F / 3
  max : 200 * log j ≤ log x
  lo : 23 * log F ≤ 10 * j * log x
  hi : 100 * j * log x ≤ 231 * log F

variable {x : ℕ}

noncomputable def spectrum (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) : Finset ℕ :=
  (l.S.powerset.image modulus).filter fun m =>
    (v.F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * v.F) ∧
    ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧ (Fintype.card ι : ℝ) / J ^ 2 ≤
      ‖∑ i, t i * χ (b i : ZMod m)‖

noncomputable def band (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) : Band M (support l) l.r b x J where
  F := v.F
  S := spectrum l b J v t
  j := v.j
  t := t
  mem_interval := fun _ h => (Finset.mem_filter.mp h).2.1
  support_subset := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    rw [support_eq l T (Finset.mem_powerset.mp hT)]
    exact Finset.image_subset_iff.mpr fun p hp => l.mem p (Finset.mem_powerset.mp hT hp)
  support_product := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    rw [support_eq l T (Finset.mem_powerset.mp hT), Finset.prod_image l.left.injective.injOn]
    exact Finset.prod_congr rfl fun p _ => l.left p
  twist_norm := ht
  moment_pos := v.pos
  scale_one_le := v.one
  scale_log_lower := v.lower
  moment_log_upper := v.max
  scale_comparison_lower := v.lo
  scale_comparison_upper := v.hi
  large_mean := fun _ h => (Finset.mem_filter.mp h).2.2

theorem covered (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) (z : Word) (j : ℕ) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (hv : v.F ≤ (modulus (active l.S z j) : ℝ) ∧ (modulus (active l.S z j) : ℝ) ≤ 2 * v.F)
    (hlarge : (Fintype.card ι : ℝ) / J ^ 2 ≤
      ‖∑ i, (t i * ∏ p ∈ l.S, z p (Additive.ofMul (u p i))) ^ j‖) :
    modulus (active l.S z j) ∈ spectrum l b J v (fun i => t i ^ j) := by
  refine Finset.mem_filter.mpr ⟨?_, hv, transfer l.prime z j b u hu t hlarge⟩
  exact Finset.mem_image.mpr ⟨active l.S z j,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

end BPSW.TestSpectrum

#check @BPSW.TestSpectrum.support_eq
#check @BPSW.TestSpectrum.covered
#print axioms BPSW.TestSpectrum.support_eq
#print axioms BPSW.TestSpectrum.covered
