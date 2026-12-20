import BPSW.SparseRowCompositeMarks
import BPSW.SelectorClassification

set_option Elab.async false
set_option maxHeartbeats 1500000

namespace BPSW.NegFifteenFullNeighbours

/-- Required residues of the input and of each of its prime factors. -/
def Residues (n : ℕ) : Prop :=
  n % 8 = 5 ∧ n % 3 = 2 ∧ n % 5 = 1 ∧ n % 7 = 1 ∧ n % 11 = 1 ∧ n % 13 = 1

private theorem jacobi_of_nat_mod {n d r : ℕ} (h : n % d = r) :
    jacobiSym (n : ℤ) d = jacobiSym (r : ℤ) d := by
  calc
    _ = jacobiSym ((n : ℤ) % (d : ℤ)) d := jacobiSym.mod_left _ _
    _ = _ := by rw [← Int.natCast_mod, h]

private theorem odd_of_five_mod_eight {n : ℕ} (h8 : n % 8 = 5) : Odd n :=
  Nat.odd_iff.mpr (by omega)

private theorem small_selector_cases {j : ℕ} (hj : j < 5) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega

/-- At the given residues the signed Selfridge characters through index
five are positive until the negative value at D = -15. -/
theorem selector_characters_of_residues {n : ℕ} (h : Residues n) :
    (∀ j < 5, jacobiSym (selfridgeD j) n = 1) ∧ jacobiSym (selfridgeD 5) n = -1 := by
  obtain ⟨h8, h3, h5, h7, h11, h13⟩ := h
  have hOdd := odd_of_five_mod_eight h8
  have hAt3 : jacobiSym (n : ℤ) 3 = -1 := (jacobi_of_nat_mod h3).trans (by norm_num)
  have hAt5 : jacobiSym (n : ℤ) 5 = 1 := (jacobi_of_nat_mod h5).trans (jacobiSym.one_left _)
  have hAt7 : jacobiSym (n : ℤ) 7 = 1 := (jacobi_of_nat_mod h7).trans (jacobiSym.one_left _)
  have hAt9 : jacobiSym (n : ℤ) 9 = 1 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, jacobiSym.pow_right, hAt3]
    norm_num
  have hAt11 : jacobiSym (n : ℤ) 11 = 1 := (jacobi_of_nat_mod h11).trans (jacobiSym.one_left _)
  have hAt13 : jacobiSym (n : ℤ) 13 = 1 := (jacobi_of_nat_mod h13).trans (jacobiSym.one_left _)
  have hAt15 : jacobiSym (n : ℤ) 15 = -1 := by
    rw [show (15 : ℕ) = 3 * 5 by decide, jacobiSym.mul_right, hAt3, hAt5, mul_one]
  constructor
  · intro j hj
    rw [selfridge_jacobi_reciprocity hOdd]
    rcases small_selector_cases hj with rfl | rfl | rfl | rfl | rfl
    · exact hAt5
    · exact hAt7
    · exact hAt9
    · exact hAt11
    · exact hAt13
  · rw [selfridge_jacobi_reciprocity hOdd]
    exact hAt15

private theorem not_square_of_five_mod_eight {n : ℕ} (h8 : n % 8 = 5) (a : ℕ) :
    n ≠ a ^ 2 := by
  intro hn
  have hCheck : ∀ i : Fin 8, i.val ^ 2 % 8 ≠ 5 := by decide
  apply hCheck ⟨a % 8, Nat.mod_lt _ (by decide)⟩
  change (a % 8) ^ 2 % 8 = 5
  rw [← Nat.pow_mod, ← hn]
  exact h8

/-- The residue conditions alone give the literal input guards and actual
first selection of D = -15 with Q = 4. -/
theorem inputGuards_of_residues {n : ℕ} (h : Residues n) : InputGuards n 5 := by
  have hn : 3 ≤ n := by have := h.1; omega
  have hOdd := odd_of_five_mod_eight h.1
  obtain ⟨hEarlier, hSelected⟩ := selector_characters_of_residues h
  have hGcd (j : ℕ) (hj : j ≤ 5) : (selfridgeD j).natAbs.gcd n = 1 := by
    by_contra hb
    have hb' : (selfridgeD j).gcd n ≠ 1 := by
      simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hb
    have hZero := jacobiSym.eq_zero_iff.mpr ⟨by omega, hb'⟩
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · rw [hEarlier j hj'] at hZero
      norm_num at hZero
    · rw [hSelected] at hZero
      norm_num at hZero
  have hSelector : Selected n 5 := by
    refine ⟨⟨hSelected, fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [hEarlier j hj]
      norm_num
    · unfold NoProperFactorAt
      rw [hGcd j hj]
      omega
  refine ⟨hn, hOdd, not_square_of_five_mod_eight h.1, hSelector, ?_⟩
  have hQ : Nat.Coprime 4 n := by
    simpa only [Nat.reducePow] using (Nat.coprime_two_left.mpr hOdd).pow_left 2
  rw [show (selfridgeQ 5).natAbs = 4 by decide]
  exact hQ.gcd_eq_one

/-- Full predecessors and successors yield passage of the original
strong-strong and weak-weak rows at the actual minus-fifteen selector. -/
theorem original_ss_ww_of_full_neighbours {N : ℕ}
    (hSq : Squarefree N) (hN : Residues N)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → Residues p)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1) :
    bpswSS N = true ∧ bpswWW N = true := by
  have hInert (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : p % 8 = 5 ∧ jacobiSym (-15) p = -1 := by
    have hpRes := hPrime p hp hpN
    exact ⟨hpRes.1, by
      simpa only [SparseRowCompositeMarks.selector_neg_fifteen_and_neg_seven.1] using
        (selector_characters_of_residues hpRes).2⟩
  have hCrit := SparseRowCompositeMarks.neg_fifteen_sparse_successor_iff (fun _ => 1)
    (inputGuards_of_residues hN) hSq hN.1 hInert hPred
    (fun p hp hpN => by simpa only [Nat.div_one] using hSucc p hp hpN)
    (fun _ _ _ => ⟨one_dvd _, Nat.coprime_one_left _⟩)
  dsimp only at hCrit
  refine ⟨hCrit.2.2.mpr ?_, hCrit.2.1.mpr ?_⟩
  all_goals
    intro p hp hpN
    rw [Nat.gcd_one_left]
    exact one_dvd _

/-- A composite witness with the precise local conditions of the
minus-fifteen full-neighbour family. -/
structure FullNeighbourWitness (N : ℕ) : Prop where
  not_prime : ¬ N.Prime
  squarefree : Squarefree N
  residues : Residues N
  prime_residues : ∀ p : ℕ, p.Prime → p ∣ N → Residues p
  predecessors : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1
  successors : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1

/-- Existence of a composite witness refutes both literal Boolean
correctness statements. -/
theorem not_correct_ss_ww_of_exists_full_neighbours (hExists : ∃ N, FullNeighbourWitness N) :
    (¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n) ∧
      (¬ ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) := by
  obtain ⟨N, hN⟩ := hExists
  obtain ⟨hSS, hWW⟩ := original_ss_ww_of_full_neighbours hN.squarefree hN.residues hN.prime_residues
    hN.predecessors hN.successors
  exact ⟨fun h => hN.not_prime ((h N).mp hSS), fun h => hN.not_prime ((h N).mp hWW)⟩

end BPSW.NegFifteenFullNeighbours

#check @BPSW.NegFifteenFullNeighbours.selector_characters_of_residues
#check @BPSW.NegFifteenFullNeighbours.inputGuards_of_residues
#check @BPSW.NegFifteenFullNeighbours.original_ss_ww_of_full_neighbours
#check @BPSW.NegFifteenFullNeighbours.not_correct_ss_ww_of_exists_full_neighbours
#print axioms BPSW.NegFifteenFullNeighbours.selector_characters_of_residues
#print axioms BPSW.NegFifteenFullNeighbours.inputGuards_of_residues
#print axioms BPSW.NegFifteenFullNeighbours.original_ss_ww_of_full_neighbours
#print axioms BPSW.NegFifteenFullNeighbours.not_correct_ss_ww_of_exists_full_neighbours
