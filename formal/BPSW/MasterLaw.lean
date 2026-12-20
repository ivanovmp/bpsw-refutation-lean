import BPSW.MasterAverage
import BPSW.MasterCrt

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterLaw

open MasterBernoulli MasterAverage MasterCrt JointBernoulli MasterThinning
variable {S : Finset ℕ}

theorem coprime_product (hs : Primes S) {p : ℕ} (hp : p.Prime) (hn : p ∉ S) :
    p.Coprime (modulus S) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hz : modulus S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (hs _ h).ne_zero
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩
  exact hn ((Nat.primeFactors_prod hs) ▸ hm)

theorem squarefree (hs : Primes S) : Squarefree (modulus S) := by
  induction S using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p S hp ih =>
    have hp' := hs p (Finset.mem_insert_self _ _)
    have hS : Primes S := fun _ h => hs _ (Finset.mem_insert_of_mem h)
    unfold modulus
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul (coprime_product hS hp' hp)).mpr ⟨hp'.squarefree, ih hS⟩

noncomputable def weight (S : Finset ℕ) (p : ℕ → ℝ) (W : ℕ) : ℝ :=
  bernoulliWeight S p W.primeFactors

theorem image_mass (hs : Primes S) (p : ℕ → ℝ) (U : Finset (Finset ℕ))
    (hU : U ⊆ S.powerset) :
    (∑ W ∈ U.image modulus, weight S p W) =
      ∑ J ∈ U, bernoulliWeight S p J := by
  have he (J : Finset ℕ) (hJ : J ∈ U) : (modulus J).primeFactors = J :=
    Nat.primeFactors_prod fun _ h => hs _ (Finset.mem_powerset.mp (hU hJ) h)
  have hi : Set.InjOn modulus ↑U := by
    intro I hI J hJ h
    exact (he I hI).symm.trans ((congrArg Nat.primeFactors h).trans (he J hJ))
  rw [Finset.sum_image hi]
  exact Finset.sum_congr rfl fun J hJ => by rw [weight, he J hJ]

theorem inclusion (p : ℕ → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (W : ℕ)
    (hW : W.primeFactors ⊆ S) :
    weight S p W ≤ ∏ i ∈ W.primeFactors, p i := by
  have hi : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim (α := DecidableEq ℕ) _ _
  have h := sum_containing_eq_prod S _ p hW
  rw [hi] at h
  rw [← h]
  exact Finset.single_le_sum (f := bernoulliWeight S p)
    (fun A hA => positive hp A (Finset.mem_filter.mp hA).1)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW, Finset.Subset.rfl⟩)

end BPSW.MasterLaw
#check @BPSW.MasterLaw.coprime_product
#print axioms BPSW.MasterLaw.coprime_product
#check @BPSW.MasterLaw.squarefree
#print axioms BPSW.MasterLaw.squarefree
#check @BPSW.MasterLaw.image_mass
#print axioms BPSW.MasterLaw.image_mass
#check @BPSW.MasterLaw.inclusion
#print axioms BPSW.MasterLaw.inclusion
