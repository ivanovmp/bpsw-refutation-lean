import BPSW.PrimeClassPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkSplit


variable {V P T : Finset ℕ} {u v : ℕ}

def hits (P : Finset ℕ) (v u : ℕ) := P.filter (fun p => u*v ≡ 1 [MOD p])
def bad (P : Finset ℕ) (v u : ℕ) := u.primeFactors ∪ hits P v u

def Fiber (v u : ℕ) (V T : Finset ℕ) : Prop :=
  (∀ p ∈ T, u*v ≡ 1 [MOD p]) ∧ V \ T ⊆ u.primeFactors

theorem exclusive {p : ℕ} (h : p ∈ u.primeFactors) : ¬u*v ≡ 1 [MOD p] := by
  intro he
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h) v
  have hz : 1 ≡ 0 [MOD p] := he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hz)

theorem fiber (ht : T ⊆ V ∩ P) :
    Fiber v u V T ↔ V ⊆ bad P v u ∧ T = V ∩ hits P v u := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro p hp
      by_cases he : p ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp (ht he)).2,h1 p he⟩)
      exact Finset.mem_union_left _ (h2 (Finset.mem_sdiff.mpr ⟨hp,he⟩))
    · ext p
      constructor
      · intro hp
        obtain ⟨hv,hh⟩ := Finset.mem_inter.mp (ht hp)
        exact Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨hh,h1 p hp⟩⟩
      intro hp
      obtain ⟨hv,hh⟩ := Finset.mem_inter.mp hp
      by_contra h
      exact exclusive (h2 (Finset.mem_sdiff.mpr ⟨hv,h⟩)) (Finset.mem_filter.mp hh).2
  · rintro ⟨h,rfl⟩
    refine ⟨fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2,?_⟩
    intro p hp
    obtain ⟨hv,hh⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp (h hv)).resolve_right fun he => hh (Finset.mem_inter.mpr ⟨hv,he⟩)

theorem indicator (u v : ℕ) (V P : Finset ℕ) :
    (if V ⊆ bad P v u then (1:ℝ) else 0) =
      ∑ T ∈ (V ∩ P).powerset, if Fiber v u V T then (1:ℝ) else 0 := by
  have he : V ∩ hits P v u ∈ (V ∩ P).powerset := by
    refine Finset.mem_powerset.mpr ?_
    intro p hp
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr ⟨hl,(Finset.mem_filter.mp hr).1⟩
  rw [Finset.sum_eq_single_of_mem _ he]
  · simp [fiber (Finset.mem_powerset.mp he)]
  · intro T ht hn
    simp [fiber (Finset.mem_powerset.mp ht),hn]

noncomputable def cost (X : Finset ℕ) (v : ℕ) (V T : Finset ℕ) :=
  ∑ u ∈ X, if Fiber v u V T then (1:ℝ) else 0

theorem split (X : Finset ℕ) (v : ℕ) (V P : Finset ℕ) :
    price X (fun _ => 1) (bad P v) V = ∑ T ∈ (V ∩ P).powerset, cost X v V T := by
  simp only [price,indicator,cost]
  exact Finset.sum_comm

end BPSW.MarkSplit

#check @BPSW.MarkSplit.exclusive
#check @BPSW.MarkSplit.fiber
#check @BPSW.MarkSplit.indicator
#check @BPSW.MarkSplit.split
#print axioms BPSW.MarkSplit.exclusive
#print axioms BPSW.MarkSplit.fiber
#print axioms BPSW.MarkSplit.indicator
#print axioms BPSW.MarkSplit.split
