import BPSW.GramOwn
import BPSW.GramEnds

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical

namespace BPSW.GramBudget

open MinorCase (Data)
open MinorMidpoint (Point Site space)
open MinorActualDegree (Family Good)
open MinorArray (Pick total)
open MinorTarget (width)
open MinorOrbit (sqNorm size)
open MinorNetwork (graph)
open GramEnds (Draw Filler Selection Allowed ends site)
open GramTagLift (Index)

noncomputable def draws (d : Data) : Finset (Draw d) :=
  (Finset.univ : Finset (Draw d)).filter (Allowed d)

noncomputable def mass (d : Data) (t : Point) (r : Draw d) (f : Family d) : ℝ :=
  ∑ x ∈ ends d t r, sqNorm (GramOwn.value d r f x)

theorem rate_nonneg (d : Data) (r : Draw d) : 0 ≤ MinorGraph.rate d.i r := by
  have hv : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  exact div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hv)

theorem mass_nonneg (d : Data) (t : Point) (r : Draw d) (f : Family d) :
    0 ≤ mass d t r f := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def invSelection (d : Data) : ℝ :=
  1/(↑(width d.b+1:ℕ):ℝ)^8000

private theorem invSelection_nonneg (d : Data) : 0 ≤ invSelection d :=
  div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)

private theorem rate_le {d : Data} {r : Draw d} (hr : Allowed d r) :
    MinorGraph.rate d.i r ≤ invSelection d := by
  have hΔ := (MinorPieces.size d.hf r.2).1
  have hlo : 2^d.i ≤ total r.2 := by
    rw [← hr.1]
    exact Nat.pow_log_le_self _ hΔ.ne'
  have hh : (↑(2^d.i:ℕ):ℝ)/(total r.2:ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hΔ)).mpr (by exact_mod_cast hlo)
  have hv := MinorVertex.one_le d.hf
  calc
    _ = ((↑(2^d.i:ℕ):ℝ)/(total r.2:ℝ)) * (invSelection d/MinorProb.V d.I d.P) := by
      rw [MinorGraph.rate, d.hf.card, invSelection, div_div, div_mul_div_comm, mul_one, mul_assoc]
    _ ≤ 1*(invSelection d/MinorProb.V d.I d.P) := mul_le_mul_of_nonneg_right hh
      (div_nonneg (invSelection_nonneg d) (zero_le_one.trans hv))
    _ = invSelection d/MinorProb.V d.I d.P := one_mul _
    _ ≤ _ := div_le_self (invSelection_nonneg d) hv

private theorem sum_injective_family {α β γ : Type} [Fintype α]
    (E : α → Finset β) (T : Finset γ) (g : α → β → γ) (F : γ → ℝ)
    (hmap : ∀ a x, x ∈ E a → g a x ∈ T)
    (hinj : ∀ a x, x ∈ E a → ∀ b y, y ∈ E b → g a x = g b y → a = b ∧ x = y)
    (hn : ∀ z ∈ T, 0 ≤ F z) :
    (∑ a : α, ∑ x ∈ E a, F (g a x)) ≤ ∑ z ∈ T, F z := by
  let S := (Finset.univ : Finset α).sigma E
  let G (a : Sigma (fun _ : α => β)) := g a.1 a.2
  have hsub : S.image G ⊆ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hmap a.1 a.2 (Finset.mem_sigma.mp ha).2
  have hI : Set.InjOn G S := by
    intro a ha b hb he
    obtain ⟨h₁,h₂⟩ := hinj a.1 a.2 (Finset.mem_sigma.mp ha).2 b.1 b.2 (Finset.mem_sigma.mp hb).2 he
    exact Sigma.ext h₁ (heq_of_eq h₂)
  calc
    _ = ∑ a ∈ S, F (G a) := by simp only [S, G, Finset.sum_sigma]
    _ = ∑ z ∈ S.image G, F z := (Finset.sum_image hI).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hn z hz)

private theorem sum_sites {d : Data} {t : Point} (q : Selection d) (f : Family d) :
    (∑ X : Filler d, ∑ x ∈ ends d t (q,X), sqNorm (f (site d (q,X) x))) ≤
      size (graph d t) f := by
  change _ ≤ ∑ z ∈ space d t, sqNorm (f z)
  exact sum_injective_family (fun X : Filler d => ends d t (q,X)) (space d t)
    (fun X x => site d (q,X) x) (fun z => sqNorm (f z))
    (fun _ _ hx => (GramEnds.mem.mp hx).2.1)
    (fun _ _ hx _ _ hy he => GramEnds.inject (q:=q) hx hy he)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)


private theorem by_selection {d : Data} {t : Point} {f : Family d} (hf : Good d t f)
    (q : Selection d) :
    (∑ X : Filler d, mass d t (q,X) f) ≤
      (1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) f := by
  let C := 1/(↑(2^d.y:ℕ):ℝ)
  calc
    _ ≤ ∑ X : Filler d, ∑ x ∈ ends d t (q,X), C*sqNorm (f (site d (q,X) x)) :=
      Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun x hx => GramOwn.bound hf hx
    _ = C*(∑ X : Filler d, ∑ x ∈ ends d t (q,X), sqNorm (f (site d (q,X) x))) := by
      simp only [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sites q f) (div_nonneg zero_le_one (Nat.cast_nonneg _))

theorem bound {d : Data} {t : Point} {f : Family d} (hf : Good d t f) :
    (∑ r ∈ draws d, MinorGraph.rate d.i r * mass d t r f) ≤
      (1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) f := by
  let C := 1/(↑(2^d.y:ℕ):ℝ)
  have hcard : Fintype.card (Selection d) = (width d.b+1)^8000 := by
    simp only [Selection, Pick, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, d.hf.card]
  calc
    _ ≤ ∑ r ∈ draws d, invSelection d * mass d t r f :=
      Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
        (rate_le (Finset.mem_filter.mp hr).2) (mass_nonneg d t r f)
    _ ≤ ∑ r : Draw d, invSelection d * mass d t r f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun r _ _ => mul_nonneg (invSelection_nonneg d) (mass_nonneg d t r f))
    _ = invSelection d * (∑ q : Selection d, ∑ X : Filler d, mass d t (q,X) f) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ invSelection d * (∑ _q : Selection d, C*size (graph d t) f) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => by_selection hf q) (invSelection_nonneg d)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow, invSelection,
        ← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))), one_mul]

end BPSW.GramBudget

#check @BPSW.GramBudget.draws
#print axioms BPSW.GramBudget.draws
#check @BPSW.GramBudget.mass
#print axioms BPSW.GramBudget.mass
#check @BPSW.GramBudget.rate_nonneg
#print axioms BPSW.GramBudget.rate_nonneg
#check @BPSW.GramBudget.mass_nonneg
#print axioms BPSW.GramBudget.mass_nonneg
#check @BPSW.GramBudget.bound
#print axioms BPSW.GramBudget.bound
