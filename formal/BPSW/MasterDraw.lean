import BPSW.MasterExperiment
import BPSW.RoughSize

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterDraw

open MasterExperiment MasterAssembly MasterCrt MasterAverage MasterDeletion JointBernoulli
open MasterRecord RoughSize

theorem char_bound (x : ℕ) [NeZero x] : Fintype.card (Ch x) ≤ x := by
  unfold Ch NegFifteenClass.Char
  rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : (ZMod x)ˣ ≃ Additive (ZMod x)ˣ).symm]
  exact unit_card x

/-- Only one successful realization of the point coins for each
selected subset is required. The empty master is allowed here. -/
theorem of_event {J F : Finset ℕ} (hj : Primes J)
    (b : ℕ → (ZMod (modulus J))ˣ)
    {d P : ℕ} [NeZero d] [NeZero P] {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ) (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (T : Finset ℕ) (event : Finset ℕ → Prop) (q : ℕ → ℝ)
    {B D m h s A t l k N : ℕ} {e ρ θ quota : ℝ}
    (hR : ∀ a, R a ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ quota)
    (hp : ∀ i ∈ J, 0 ≤ q i ∧ q i ≤ ρ)
    (hprob : θ ≤ chance J q event)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      (θ - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * quota)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hall : ∀ sel ⊆ J, event sel → ∀ X : Finset ℕ, X.card < h*s → (X ∩ sel).card ≤ k →
      ready F b u v r (includeAt hj) T X sel D l t e quota) :
    Nonempty (Draw F (modulus J) b t (h*s) (d * P * A ^ s) d R) := by
  have heq : (modulus J).primeFactors = J := Nat.primeFactors_prod hj
  refine ⟨{
    P := P
    u := u
    v := v
    r := r
    α := includeAt hj
    B := B
    D := D
    m := m
    h := h
    s := s
    A := A
    e := e
    steps := rfl
    price := ?_
    hR := (NeZero.pos (R 0)).trans_le (hR 0)
    hF := fun a => (char_bound (R a)).trans (hR a)
    hB := hB
    hD := hD
    hbin := hbin
    hsmall := hsmall
    Ω := Finset ℕ
    outcomes := J.powerset.filter event
    T := T
    selected := id
    p := q
    w := bernoulliWeight J q
    l := l
    N := N
    k := k
    ρ := ρ
    quota := quota
    hρ := hρ
    hρ1 := hρ1
    hq := hq
    hp := heq.symm ▸ hp
    hw := ?_
    hLower := hLower.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub hprob le_rfl) hq)
    hNeed := hNeed
    uniform := ?_ }⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (char_bound d) (char_bound P))
  · rw [heq]
    exact restrict_law (fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans hρ1⟩) event
  · intro sel hsel
    obtain ⟨hsub, hgood⟩ := Finset.mem_filter.mp hsel
    exact hall sel (Finset.mem_powerset.mp hsub) hgood

end BPSW.MasterDraw
#check @BPSW.MasterDraw.char_bound
#print axioms BPSW.MasterDraw.char_bound
#check @BPSW.MasterDraw.of_event
#print axioms BPSW.MasterDraw.of_event
