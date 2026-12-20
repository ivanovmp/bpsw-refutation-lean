import BPSW.MinorFill
import BPSW.MinorProb

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPad


open BPSW.MinorArray BPSW.MinorEnd BPSW.MinorCount BPSW.MinorCell BPSW.TagChoice
open BPSW.PairTags BPSW.BandFamily BPSW.MinorFill BPSW.MinorAverage
open BPSW.MinorProb (prob Valid)
variable {J b N k v y L V m : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ}

abbrev Draw (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Pick I (m+1) × Arr I P m

noncomputable def μ (z : Draw I P m) := prob z.2 / (↑(m+1:ℕ):ℝ)^I.card

def accept (f g : Tags I P) (z : Draw I P m) := Valid z.2 f g

def test (F : Tests I P (m+1)) (f g : Tags I P) (z : Draw I P m) := pass F z.1 z.2 f g

theorem uniform (u : Arr I P m → ℝ) :
    (∑ z : Draw I P m, u z.2 / (↑(m+1:ℕ):ℝ)^I.card) = ∑ X, u X := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_div]
  simp only [Pick,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  exact mul_div_cancel₀ _ (by positivity)

theorem mass (hf : Family J b I P) (m : ℕ) :
    (∑ z : Draw I P m, μ z) = 1 :=
  (uniform prob).trans (MinorProb.mass hf m)

theorem failure (hf : Family J b I P) (hj : 3*J ≤ b) (hb : 2 ≤ b) (hm : m ≤ b)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, b^222 ≤ p) (f g : Tags I P) :
    (∑ z : Draw I P m, if accept f g z then 0 else μ z) ≤ 1/(b:ℝ)^218 := by
  have he := uniform (m:=m) (fun X => if Valid X f g then 0 else prob X)
  have he' : (∑ z : Draw I P m, if accept f g z then 0 else μ z) =
      ∑ X : Arr I P m, if Valid X f g then 0 else prob X := by
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold μ accept
    split <;> simp
  rw [he']
  refine (MinorProb.loss hf (one_le_pow₀ (by omega : 1 ≤ b)) hp f g).trans ?_
  rw [Nat.cast_pow]
  exact budget hj hm hb

theorem cost (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hj : 3*J ≤ b) (hb : 2 ≤ b) (hm : m ≤ b)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, b^222 ≤ p) {F : Tests I P (m+1)}
    (hF : Safe F b (2^v)) (f g : Tags I P)
    (ha : 2^y ≤ product f ∧ product f < 2*2^y)
    (hc : 2^y ≤ product g ∧ product g < 2*2^y) (hac : (product f).Coprime (product g))
    {z : ℤ} (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) :
    (∑ p ∈ layer (product f) (product g) S T D B z,
      |1 - kept μ (accept f g) (test F f g) p|) ≤ 2*(L:ℝ)*V/↑(2^y:ℕ)/(b:ℝ)^216 := by
  have hY := large h (by omega)
  have hA := hY.trans_le ha.1
  have hC := hY.trans_le hc.1
  refine MinorAverage.loss hb ?_ ?_ (mass hf m) (failure hf hj hb hm hp f g) ?_
  · rw [le_div_iff₀ (by positivity)]
    rw [mul_assoc (2:ℝ)]
    exact_mod_cast count h hA ha.2 ha.1 (by omega) hc.2 hac hz
  · intro w
    have hv : 0 ≤ MinorProb.V I P :=
      Finset.prod_nonneg fun i hi => zero_le_one.trans (hf.size i hi).1
    unfold μ prob
    positivity
  intro w hw
  obtain ⟨hu,h1,h2⟩ := hw
  exact valid h hF w.1 w.2 f g ((unique_fill _ _ _).mpr ⟨hu,h1⟩)
    ((unique_fill _ _ _).mpr ⟨hu,h2⟩) hA hC ha hc hac hz

end BPSW.MinorPad

#check @BPSW.MinorPad.uniform
#check @BPSW.MinorPad.mass
#check @BPSW.MinorPad.failure
#check @BPSW.MinorPad.cost
#print axioms BPSW.MinorPad.uniform
#print axioms BPSW.MinorPad.mass
#print axioms BPSW.MinorPad.failure
#print axioms BPSW.MinorPad.cost
