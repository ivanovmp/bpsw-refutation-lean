import BPSW.MasterWeights

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterModulus

open MasterEnergy MasterUpper MasterWeights MasterException
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A modulus in the given positive-mass subset fails the lower count.
The inputs use only prime sizes, inclusion bounds and natural powers.
The unit points are the actual residues of the distinct prefix primes. -/
theorem exists_modulus (S : Finset ℕ) (b : ι → ℕ) (w p : ℕ → ℝ)
    (T : Finset ↥S) {a X z k j L R M d n : ℕ}
    (hinj : Function.Injective b) (hb : ∀ i, (b i).Prime) (hbX : ∀ i, b i ≤ X)
    (hX : 0 < X) (hz : 2 ≤ z) (hpow : X ^ j ≤ z ^ L)
    (hs : ∀ W ∈ S, Squarefree W) (hk : ∀ W ∈ S, W.primeFactors.card ≤ k)
    (hc : ∀ W : ↥S, ∀ i, (b i).Coprime W.val)
    (ha : 1 ≤ a)
    (hp : ∀ W ∈ S, ∀ r ∈ W.primeFactors, z ≤ r ∧ r ≤ X ∧
      0 ≤ p r ∧ p r * (r : ℝ) ≤ a)
    (hw : ∀ W ∈ S, 0 ≤ w W) (hinc : ∀ W ∈ S, w W ≤ ∏ r ∈ W.primeFactors, p r)
    (htotal : ∑ W ∈ S, w W ≤ 1) (hmass : 1 ≤ (M : ℝ) * (∑ W ∈ T, w W.val))
    (hdiag : X ^ k * j ^ j ≤ (Fintype.card ι) ^ j)
    (hgap : M * (R * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < d ^ n) :
    letI : ∀ W : ↥S, NeZero W.val := fun W => ⟨(hs _ W.property).ne_zero⟩
    ∃ W ∈ T, R * (Finset.univ.filter fun χ : AddChar (Additive ((ZMod W.val)ˣ)) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 *
        ‖characterSum (fun i => ZMod.unitOfCoprime (b i) (hc W i)) χ‖).card < d ^ n := by
  have h : MomentData S b w X z j L ((a : ℝ) ^ k) := by
    refine ⟨hinj, hb, hbX, hz, hpow, hs, ?_, hw, by positivity, ?_⟩
    · intro W hW r hr hd
      exact (hp W hW r (hr.mem_primeFactors hd (hs W hW).ne_zero)).1
    · intro W hW
      exact weight_le_power p (hs W hW) (hk W hW) (by exact_mod_cast ha)
        (hw W hW) (hinc W hW) (fun r hr => (hp W hW r hr).2.2)
  have hsum := total_le_power hX hw htotal hs hk (fun W hW r hr => (hp W hW r hr).2.1)
  exact exists_sparse S b w (fun W i => ZMod.unitOfCoprime (b i) (hc W i))
    (fun W i => ZMod.coe_unitOfCoprime _ _) h T
    (numerical_gap Fintype.card_pos hsum hdiag T hmass hgap)

end BPSW.MasterModulus

#check @BPSW.MasterModulus.exists_modulus
#print axioms BPSW.MasterModulus.exists_modulus
