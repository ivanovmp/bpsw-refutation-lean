import BPSW.MasterLaw
import BPSW.MasterAssembly

set_option Elab.async false
set_option maxHeartbeats 420000
open scoped BigOperators Classical
namespace BPSW.MasterExperiment

open MasterBernoulli MasterAverage MasterLaw MasterAssembly MasterCrt

/-- A one-stage success estimate on the actual label population.
Both success and its interpretation use the same event. -/
structure Experiment where
  F : Finset ℕ
  nonempty : F.Nonempty
  labels : Finset ℕ
  primes : Primes F
  high : Primes labels
  disj : Disjoint F labels
  p : ℕ → ℝ
  q : ℕ → ℝ
  event : Finset ℕ → Prop
  θ : ℝ
  a : ℕ
  X : ℕ
  z : ℕ
  k : ℕ
  j : ℕ
  L : ℕ
  cost : ℕ
  M : ℕ
  t : ℕ
  n : ℕ
  hθ : 0 ≤ θ
  hM : 0 < M
  bounds : ∀ i ∈ labels, 0 ≤ p i ∧ p i ≤ 1
  thinBounds : ∀ i ∈ labels, 0 ≤ q i ∧ q i ≤ 1
  size : ∀ i ∈ F, i ≤ X
  hX : 0 < X
  hz : 2 ≤ z
  hpow : X ^ j ≤ z ^ L
  ha : 1 ≤ a
  hp : ∀ r ∈ labels, z ≤ r ∧ r ≤ X ∧ p r * (r : ℝ) ≤ a
  diag : X ^ k * j ^ j ≤ (Fintype.card ↥F) ^ j
  gap : M * (cost * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < t ^ n
  success : θ + (∑ i ∈ labels, p i) / ((k : ℝ)+1) + 1 / M ≤
    chance labels (fun i => p i * q i) event
  interpret : ∀ J ⊆ labels, J.card ≤ k → θ ≤ chance J q event →
    ∃ (b : ℕ → (ZMod (modulus J))ˣ) (d : ℕ) (_ : NeZero d)
      (R : ℕ → ℕ) (_ : ∀ a, NeZero (R a)),
      (∀ i ∈ F, (b i : ZMod (modulus J)) = i) ∧ Nonempty (Draw F (modulus J) b t n cost d R)

theorem exists_assembly (m : Experiment) : Nonempty Assembly := by
  let U := masters m.labels m.q m.event m.k m.θ
  let S := U.image modulus
  have hU : U ⊆ m.labels.powerset := Finset.filter_subset _ _
  have prime (J : Finset ℕ) (hJ : J ∈ U) : Primes J :=
    fun _ hj => m.high _ (Finset.mem_powerset.mp (hU hJ) hj)
  have he (W : ℕ) (hW : W ∈ S) : W.primeFactors ∈ U ∧ Squarefree W := by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨by rw [show (modulus J).primeFactors = J from Nat.primeFactors_prod (prime J hJ)]
              exact hJ, MasterLaw.squarefree (prime J hJ)⟩
  have hsub (W : ℕ) (hW : W ∈ S) := Finset.mem_powerset.mp (hU (he W hW).1)
  have hc (W : ↥S) (i : ↥m.F) : i.val.Coprime W.val := by
    have hh := coprime_product (prime _ (he _ W.property).1) (m.primes _ i.property)
      (fun hi => Finset.disjoint_left.mp m.disj i.property (hsub _ W.property hi))
    rwa [show modulus W.val.primeFactors = W.val from
      Nat.prod_primeFactors_of_squarefree (he _ W.property).2] at hh
  have hi (W : ℕ) (hW : W ∈ S) :
      ∃ (b : ℕ → (ZMod W)ˣ) (d : ℕ) (_ : NeZero d)
        (R : ℕ → ℕ) (_ : ∀ a, NeZero (R a)),
        (∀ i ∈ m.F, (b i : ZMod W) = i) ∧ Nonempty (Draw m.F W b m.t m.n m.cost d R) := by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨hJM, hsize, hmass⟩ := Finset.mem_filter.mp hJ
    exact m.interpret J (Finset.mem_powerset.mp hJM) hsize hmass
  have hm := image_mass m.high m.p U hU
  refine ⟨{
    F := m.F
    nonempty := m.nonempty
    S := S
    T := S.attach
    p := m.p
    w := weight m.labels m.p
    a := m.a
    X := m.X
    z := m.z
    k := m.k
    j := m.j
    L := m.L
    cost := m.cost
    M := m.M
    t := m.t
    n := m.n
    primes := m.primes
    size := m.size
    hX := m.hX
    hz := m.hz
    hpow := m.hpow
    hs := fun W hW => (he W hW).2
    hk := fun W hW => (Finset.mem_filter.mp (he W hW).1).2.1
    hc := hc
    ha := m.ha
    hp := ?_
    hw := fun W hW => positive m.bounds _ (hU (he W hW).1)
    hinc := fun W hW => inclusion m.p m.bounds W (hsub W hW)
    total := ?_
    mass := ?_
    diag := m.diag
    gap := m.gap
    good := ?_ }⟩
  · intro W hW r hr
    have hh := hsub W hW hr
    obtain ⟨h₁, h₂, h₃⟩ := m.hp r hh
    exact ⟨h₁, h₂, (m.bounds r hh).1, h₃⟩
  · refine hm.trans_le ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hU (fun A hA _ => positive m.bounds A hA)).trans_eq
      (total m.labels m.p)
  · rw [Finset.sum_attach S (weight m.labels m.p), hm, mul_comm]
    have hpos : (0 : ℝ) < m.M := by exact_mod_cast m.hM
    exact (div_le_iff₀ hpos).mp (good_mass m.labels m.p m.q m.event m.k m.hθ
      m.bounds m.thinBounds m.success)
  · intro W _
    obtain ⟨b, d, hd, R, hR, hb, a⟩ := hi _ W.property
    refine ⟨b, d, hd, R, hR, ?_, a⟩
    intro i
    exact Units.ext ((hb _ i.property).trans (ZMod.coe_unitOfCoprime _ _).symm)

end BPSW.MasterExperiment
#check @BPSW.MasterExperiment.exists_assembly
#print axioms BPSW.MasterExperiment.exists_assembly
