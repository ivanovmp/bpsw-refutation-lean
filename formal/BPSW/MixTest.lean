import BPSW.MixPair
import BPSW.MixFibre
import BPSW.MixCount

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli BPSW.MixPair

namespace BPSW.MixTest

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {a : Finset β}
    {R : ℕ → ℕ} (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    {L H J j : ℕ}

noncomputable def words (c : Cut P a) (L H J j : ℕ) :=
  Finset.univ.filter fun ν : Ch (modulus c.T) =>
    mass (split c.hT).symm ν ≤ H ∧
      (j < J → mass (split c.hT).symm (ν ^ j) ≤ L)

noncomputable def names (c : Cut P a) (L H J j : ℕ) :=
  (Finset.univ : Finset (Ch d)) ×ˢ words c L H J j

noncomputable def size (c : Cut P a) (L H J j : ℕ) :=
  Fintype.card (Ch d) *
    (if j < J then min (H^3 * 2^c.T.card)
      (L^3 * 2^c.T.card * ∏ p ∈ c.T, Nat.gcd (p-1) j)
    else H^3 * 2^c.T.card)

theorem names_le (c : Cut P a) (L H J j : ℕ) :
    (names c L H J j).card ≤ size c L H J j := by
  rw [names,size,Finset.card_product,Finset.card_univ]
  apply Nat.mul_le_mul_left
  have hh := MixCount.count c.hT (words c L H J j) H fun _ h => (Finset.mem_filter.mp h).2.1
  split
  · next hj => exact le_min hh (MixCount.count_power c.hT _ j L
      (fun _ h => (Finset.mem_filter.mp h).2.2 hj))
  · exact hh

def eligible (c : Cut P a) (ε : ℝ) (J j : ℕ) (v : Ch d × Ch (modulus c.T)) (b : ℕ) :=
  ∃ χ : Ch (R b), χ ∈ bucket R J j b ∧
    (∑ i ∈ c.C.image P.b, ‖1 - v.1 (Additive.ofMul (P.v i)) * v.2 (Additive.ofMul (c.y i)) *
      χ (Additive.ofMul (r b i))‖ ^ 2) < ε

theorem member (c : Cut P a) (hg : WordGap.gap P L H a)
    {ε : ℝ} (he : 0 ≤ ε) (hs : (J : ℝ)^2 * ε ≤ c.δ)
    (v : Ch d × Ch (modulus c.T)) (b : ℕ) (hv : eligible r c ε J j v b)
    (hh : mass (split c.hT).symm v.2 ≤ H) :
    v ∈ names c L H J j := by
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hh,?_⟩⟩
  intro hj
  obtain ⟨χ,hχ,hclose⟩ := hv
  have hm : min (orderOf χ) J = j := (Finset.mem_filter.mp hχ).2
  have ho : orderOf χ = j := by omega
  have hs' : (j : ℝ)^2 * ε ≤ c.δ := by
    refine le_trans ?_ hs
    gcongr
  letI : ∀ i : c.T, Fintype (ZMod i.val)ˣ := fun _ => Fintype.ofFinite _
  exact MixFibre.power_gap (split c.hT).symm _ _ _ (r b) (hg c) _ _ χ ho hs' hh hclose

def regular (P : Population ι l d) (T : Finset ℕ) (J j : ℕ)
    (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ b ∈ T, ∀ b' ∈ T, (b,b') ∉ D →
    ∀ χ ∈ bucket R J j b, ∀ μ ∈ bucket R J j b', means P (ratio r χ μ) j

theorem cross (c : Cut P a) {ε : ℝ} (he : ε ≤ c.δ)
    {T : Finset ℕ} {D : Finset (ℕ × ℕ)} (reg : regular r P T J j D)
    (v : Ch d × Ch (modulus c.T)) (b : ℕ) (hb : b ∈ T) (h : eligible r c ε J j v b)
    (b' : ℕ) (hb' : b' ∈ T) (h' : eligible r c ε J j v b') :
    (b,b') ∈ D ∪ pairs P r T J j a := by
  by_cases hd : (b,b') ∈ D
  · exact Finset.mem_union_left _ hd
  obtain ⟨χ,hχ,hx⟩ := h
  obtain ⟨μ,hμ,hy⟩ := h'
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,χ,hχ,μ,hμ,reg b hb b' hb' hd χ hχ μ hμ,c,?_⟩)
  have hh := MixFibre.pair (c.C.image P.b)
    (fun i => v.1 (Additive.ofMul (P.v i)) * v.2 (Additive.ofMul (c.y i)))
    (fun i => χ (Additive.ofMul (r b i))) (fun i => μ (Additive.ofMul (r b' i)))
    (fun i => by rw [norm_mul,AddChar.norm_apply,AddChar.norm_apply,one_mul])
    (fun i => μ.norm_apply _) hx hy
  exact hh.le.trans (mul_le_mul_of_nonneg_left he (by norm_num))

def test (c : Cut P a) (T : Finset ℕ) (m H z : ℕ) (ε : ℝ) :=
  ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ b ∈ T, b ∉ Z →
    ∀ (ψ : Ch d) (ν : Ch (modulus c.T)) (χ : Ch (R b)),
    (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i)) *
      χ (Additive.ofMul (r b i))‖ ^ 2) < ε → m < orderOf χ → H < mass (split c.hT).symm ν

/-- All orders at least J form a single layer. A shared twist removes
both the paid and the retained coordinates before we count any pairs. -/
theorem of_pairs (c : Cut P a) (hg : WordGap.gap P L H a)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ c.δ) (hs : (J : ℝ)^2 * ε ≤ c.δ)
    {T : Finset ℕ} {D : Finset (ℕ × ℕ)} {m z : ℕ} (hm : m < J)
    (reg : ∀ j ∈ Finset.Ioc m J, regular r P T J j D)
    (t : ℕ → ℝ)
    (hp : ∀ j ∈ Finset.Ioc m J, ((pairs P r T J j a).card : ℝ) ≤ t j)
    (hcost : (∑ j ∈ Finset.Ioc m J,
      (size c L H J j : ℝ) * Real.sqrt (D.card + t j)) ≤ z) :
    test r c T m H z ε := by
  have sq (j) (hj : j ∈ Finset.Ioc m J) :
      ((D ∪ pairs P r T J j a).card : ℝ) ≤ (Real.sqrt (D.card + t j))^2 := by
    have ht := (Nat.cast_nonneg _).trans (hp j hj)
    rw [Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) ht)]
    have hu : ((D ∪ pairs P r T J j a).card : ℝ) ≤ D.card + ((pairs P r T J j a).card : ℝ) :=
      by exact_mod_cast Finset.card_union_le D (pairs P r T J j a)
    exact hu.trans (add_le_add le_rfl (hp j hj))
  obtain ⟨Z,hZ,hout⟩ := MixFibre.layers T (Finset.Ioc m J) (names c L H J)
    (eligible r c ε J) (fun j => D ∪ pairs P r T J j a)
    (fun j => Real.sqrt (D.card + t j)) (fun j => (size c L H J j : ℝ))
    (fun j _ => Nat.cast_le.mpr (names_le _ _ _ _ _)) (fun _ _ => Real.sqrt_nonneg _) sq
    (fun j hj v _ => cross r c he' (reg j hj) v)
  refine ⟨Z,Nat.cast_le.mp (hZ.trans hcost),?_⟩
  intro b hb hnb ψ ν χ hnear ho
  by_contra! hsmall
  let j := min (orderOf χ) J
  have hj : j ∈ Finset.Ioc m J := Finset.mem_Ioc.mpr ⟨lt_min ho hm,min_le_right _ _⟩
  have hel : eligible r c ε J j (ψ,ν) b :=
    ⟨χ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hnear⟩
  exact hout b hb hnb j hj (ψ,ν) (member r c hg he hs _ b hel hsmall) hel

end BPSW.MixTest

#check @BPSW.MixTest.names_le
#check @BPSW.MixTest.member
#check @BPSW.MixTest.cross
#check @BPSW.MixTest.of_pairs
#print axioms BPSW.MixTest.names_le
#print axioms BPSW.MixTest.member
#print axioms BPSW.MixTest.cross
#print axioms BPSW.MixTest.of_pairs
