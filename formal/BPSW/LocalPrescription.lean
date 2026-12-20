import BPSW.LocalImage
import BPSW.LocalPure
import BPSW.NegFifteenClass
import Mathlib.Algebra.BigOperators.Pi

set_option Elab.async false
set_option maxHeartbeats 260000
open scoped BigOperators Classical
namespace BPSW.LocalPrescription

open NegFifteenClass LocalImage LocalPure OldQuotient LocalJoin OldPowerImage

variable {ι : Type} {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

noncomputable def axis (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) : G i →* (ZMod Q)ˣ :=
  ρ.toMonoidHom.comp (MonoidHom.mulSingle G i)

noncomputable def localChar (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) :
    NegFifteenClass.Char Q →* AddChar (Additive (G i)) ℂ where
  toFun ν := pull (axis ρ i) ν
  map_one' := by apply DFunLike.ext; intro z; rfl
  map_mul' _ _ := by apply DFunLike.ext; intro z; rfl

noncomputable def readPair (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (j : ℕ) : NegFifteenClass.Char d × NegFifteenClass.Char Q →* ℂ where
  toFun z := z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))
  map_one' := by change (1 : ℂ) * 1 = 1; simp
  map_mul' x y := by
    exact mul_mul_mul_comm _ _ _ _

variable [Fintype ι]

theorem trivial_on_powers (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (m : ι → ℕ)
    (ν : NegFifteenClass.Char Q) (hν : ∀ i, orderOf (localChar ρ i ν) ∣ m i)
    (x : ∀ i, G i) : ν (Additive.ofMul (ρ (fun i => (x i)^m i))) = 1 := by
  let g : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
  change g (ρ (fun i => (x i)^m i)) = 1
  rw [← Finset.univ_prod_mulSingle (fun i => (x i)^m i), map_prod, map_prod]
  apply Finset.prod_eq_one
  intro i _
  change g (axis ρ i ((x i)^m i)) = 1
  rw [map_pow, map_pow]
  have hh := DFunLike.congr_fun (orderOf_dvd_iff_pow_eq_one.mp (hν i)) (Additive.ofMul (x i))
  rw [AddChar.pow_apply, AddChar.one_apply] at hh
  exact hh

private theorem find_orders {P : Type} [CommGroup P] [Fintype P]
    {C : ι → Type} [∀ i, CommGroup (C i)] [∀ i, Finite (C i)]
    (π : ∀ i, P →* C i) (B : Finset ℕ) (f : ℕ → P →* ℂ)
    (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1) (e : ℝ) (he : 0 ≤ e)
    (N W : ℕ) (hN : (∏ i, Nat.card (C i)) ≤ 2 ^ N)
    (hW : ∀ z, err B f z ≤ (N : ℝ)^2 * e → (∏ i, orderOf (π i z)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      ∀ z, err B f z ≤ e → ∀ i, orderOf (π i z) ∣ m i := by
  let S := Finset.univ.filter fun z => err B f z ≤ e
  let m := fun i => S.lcm fun z => orderOf (π i z)
  have hm (i : ι) : 0 < m i :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => (orderOf_pos _).ne')
  have hbound : (∏ i, m i) ≤ W^2 :=
    capacity_le Finset.univ π B f hf S he (fun _ hz => (Finset.mem_filter.mp hz).2)
      N W hN hW
  refine ⟨m, hm, hbound, ?_⟩
  intro z hz i
  exact Finset.dvd_lcm (f := fun z => orderOf (π i z)) (show z ∈ S from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

/-- Supply the pure-word condition for the physical quotient. The
cardinality cost of raising to E is just the extra torsion factor. -/
theorem prescribe (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (e : ℝ) (he : 0 ≤ e) (N W E : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hsmall : ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ (N : ℝ)^2 * e → (∏ i, orderOf (localChar ρ i ν)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      NegFifteenClass.pure B u v (localImage ρ m) e ∧
      (powerImage (localImage ρ m) E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} := by
  let f := readPair u v
  let π := fun i => (localChar ρ i).comp (MonoidHom.snd (NegFifteenClass.Char d) (NegFifteenClass.Char Q))
  have hf : ∀ j ∈ B, ∀ z, ‖f j z‖ = 1 := by
    intro j _ z
    change ‖z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))‖ = 1
    rw [norm_mul, z.1.norm_apply, z.2.norm_apply, one_mul]
  obtain ⟨m, hm, hbound, hdiv⟩ :=
    find_orders (C := fun i => AddChar (Additive (G i)) ℂ)
      (P := NegFifteenClass.Char d × NegFifteenClass.Char Q) π B f hf e he N W hN
        (by
          intro z hz
          simp only [π, MonoidHom.comp_apply]
          exact hsmall z.1 z.2 hz)
  refine ⟨m, hm, hbound, ?_, ?_⟩
  · intro ψ ν hψ z hz
    obtain ⟨x, rfl⟩ := (mem_localImage_iff ρ m z).mp hz
    have hh := hdiv (ψ, ν) hψ
    simp only [π, MonoidHom.comp_apply] at hh
    exact trivial_on_powers ρ m ν hh x
  · exact (index_powerImage_le (localImage ρ m) E).trans (Nat.mul_le_mul_right _
      ((index_le ρ m hm).trans hbound))

end BPSW.LocalPrescription
#check @BPSW.LocalPrescription.trivial_on_powers
#print axioms BPSW.LocalPrescription.trivial_on_powers
#check @BPSW.LocalPrescription.prescribe
#print axioms BPSW.LocalPrescription.prescribe
