import BPSW.ArcTuple
import Mathlib.Data.Finset.Sigma

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.TestPacking

variable {ι β : Type*}

/-- Admissible tuples use distinct points with disjoint label sets. -/
def separated (labels : ι → Finset β) {s : ℕ} (u : Fin s → ι) : Prop :=
  ∀ j k, j ≠ k → u j ≠ u k ∧ Disjoint (labels (u j)) (labels (u k))

noncomputable def tuples [Fintype ι] (A : Finset ι) (labels : ι → Finset β)
    (s : ℕ) : Finset (Fin s → ι) :=
  Finset.univ.filter (fun u => (∀ k, u k ∈ A) ∧ separated labels u)

noncomputable def conflict (A : Finset ι) (labels : ι → Finset β)
    (i : ι) : Finset ι :=
  A.filter fun d => d = i ∨ ¬ Disjoint (labels d) (labels i)

theorem conflict_card_le (A : Finset ι) (labels : ι → Finset β)
    {D L : ℕ} (hD : ∀ i ∈ A, (labels i).card ≤ D)
    (hL : ∀ r, (A.filter fun i => r ∈ labels i).card ≤ L) (i : ι) (hi : i ∈ A) :
    (conflict A labels i).card ≤ 1 + D * L := by
  let V (r : β) := A.filter fun d => r ∈ labels d
  have sub : conflict A labels i ⊆ {i} ∪ (labels i).biUnion V := by
    intro d hd
    obtain ⟨hd', h⟩ := Finset.mem_filter.mp hd
    rcases h with he | hb
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr he))
    obtain ⟨r, hr, hr'⟩ := Finset.not_disjoint_iff.mp hb
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨r, hr', Finset.mem_filter.mpr ⟨hd', hr⟩⟩))
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_singleton]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ r ∈ labels i, (V r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ labels i, L := Finset.sum_le_sum (fun r _ => hL r)
    _ = (labels i).card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hD i hi)

variable [Fintype ι]

theorem many (A : Finset ι) (labels : ι → Finset β)
    {D L : ℕ} (hD : ∀ i ∈ A, (labels i).card ≤ D)
    (hL : ∀ r, (A.filter fun i => r ∈ labels i).card ≤ L)
    {s : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hsize : R + (s : ℝ) * (1 + D * (L : ℝ)) ≤ A.card) :
    R ^ s ≤ ((tuples A labels s).card : ℝ) := by
  induction s with
  | zero =>
    have e : tuples A labels 0 = Finset.univ := by
      ext u
      simp [tuples, separated]
    simp [e]
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hsize
    have hs : R + (s : ℝ) * (1 + D * (L : ℝ)) ≤ A.card := by
      linarith only [hsize, show (0 : ℝ) ≤ 1 + D * (L : ℝ) by positivity]
    let T := tuples A labels s
    let B (u : Fin s → ι) := Finset.univ.biUnion (fun j => conflict A labels (u j))
    let V (u : Fin s → ι) := A \ B u
    have hV (u) (hu : u ∈ T) : R ≤ ((V u).card : ℝ) := by
      have hb : (B u).card ≤ s * (1 + D * L) := by
        refine Finset.card_biUnion_le.trans ?_
        have hmem := (Finset.mem_filter.mp hu).2.1
        simpa using Finset.sum_le_sum (s := Finset.univ)
          (fun j _ => conflict_card_le A labels hD hL (u j) (hmem j))
      have hc : A.card ≤ (V u).card + s * (1 + D * L) := by
        have h := Finset.card_union_le (V u) (B u)
        have hsub : A ⊆ V u ∪ B u := by
          intro d hd
          by_cases hB : d ∈ B u <;> simp [V, hB, hd]
        exact (Finset.card_le_card hsub).trans (h.trans (Nat.add_le_add_left hb _))
      have hc' : (A.card : ℝ) ≤ (V u).card + s * (1 + D * (L : ℝ)) := by
        exact_mod_cast hc
      linarith only [hs,hc']
    let extend (a : (u : Fin s → ι) × ι) : Fin (s + 1) → ι := Fin.cons a.2 a.1
    have mem (a) (ha : a ∈ T.sigma V) : extend a ∈ tuples A labels (s+1) := by
      obtain ⟨hu, hv⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hm, he⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hv', hn⟩ := Finset.mem_sdiff.mp hv
      have hh (j : Fin s) : a.2 ≠ a.1 j ∧ Disjoint (labels a.2) (labels (a.1 j)) := by
        have hnot : a.2 ∉ conflict A labels (a.1 j) := fun h =>
          hn (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
        simpa [conflict, hv'] using hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa [extend] using hv'
        | succ k => simpa [extend] using hm k
      · intro j k
        cases j using Fin.cases <;> cases k using Fin.cases
        · simp
        · rename_i k
          exact fun _ => by simpa [extend] using hh k
        · rename_i j
          exact fun _ => by simpa [extend] using And.intro (hh j).1.symm (hh j).2.symm
        · rename_i j k
          intro hne
          simpa [extend] using he j k (fun h => hne (congrArg Fin.succ h))
    have inj : Function.Injective extend := by
      rintro ⟨u,i⟩ ⟨v,d⟩ h
      have hi : i = d := by simpa [extend] using congrFun h 0
      have huv : u = v := by
        funext k
        simpa [extend] using congrFun h k.succ
      subst v d
      rfl
    calc
      _ = R ^ s * R := pow_succ _ _
      _ ≤ (T.card : ℝ) * R := mul_le_mul_of_nonneg_right (ih hs) hR
      _ ≤ ∑ u ∈ T, ((V u).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hV
      _ = ((T.sigma V).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
      _ ≤ _ := by exact_mod_cast Finset.card_le_card_of_injOn extend mem inj.injOn

end BPSW.TestPacking

#check @BPSW.TestPacking.conflict_card_le
#check @BPSW.TestPacking.many
#print axioms BPSW.TestPacking.conflict_card_le
#print axioms BPSW.TestPacking.many
