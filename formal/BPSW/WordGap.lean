import BPSW.WordRange
import BPSW.MasterAverage

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.MasterAverage BPSW.JointBernoulli

namespace BPSW.WordGap

variable {ι β κ : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d}

def gap (P : Population ι l d) (bound H : ℕ) (a : Finset β) : Prop :=
  ∀ (c : Cut P a) (ψ : Ch d) (ν : Ch (modulus c.T)),
    (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i))‖ ^ 2)
      ≤ c.δ → mass (split c.hT).symm ν ≤ bound ∨ H < mass (split c.hT).symm ν

def covers (A : κ → Band P) (bound H : ℕ) : Prop :=
  ∀ n : ℕ, bound < n → n ≤ H → ∃ j, (A j).lo < n ∧ n ≤ (A j).hi

theorem failure {A : κ → Band P} {bound H : ℕ} (hc : covers A bound H) {a : Finset β}
    (h : ¬ gap P bound H a) : ∃ j, Nonempty (Failure (A j) a) := by
  by_contra hn
  apply h
  intro c ψ ν hnear
  by_cases hb : mass (split c.hT).symm ν ≤ bound
  · exact Or.inl hb
  right
  by_contra! hh
  obtain ⟨j,hlo,hhi⟩ := hc _ (lt_of_not_ge hb) hh
  exact hn ⟨j,⟨⟨c,ψ,ν,hnear,hlo,hhi⟩⟩⟩

/-- A union bound for arbitrary events on the joint draw. The events
are allowed to overlap and to depend on every coordinate. -/
theorem remove [Fintype κ] {p : β → ℝ} (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (base keep : Finset β → Prop) (bad : κ → Finset β → Prop) (price : κ → ℝ)
    (cover : ∀ a ∈ M.powerset, base a → ¬ keep a → ∃ j, bad j a)
    (hprice : ∀ j, chance M p (fun a => base a ∧ bad j a) ≤ price j) :
    chance M p base - (∑ j, price j) ≤ chance M p (fun a => base a ∧ keep a) := by
  let w := bernoulliWeight M p
  let I (a : Finset β) (j : κ) : ℝ := if base a ∧ bad j a then w a else 0
  rw [sub_le_iff_le_add]
  calc
    _ ≤ chance M p (fun a => base a ∧ keep a) + ∑ a ∈ M.powerset, ∑ j, I a j := by
      unfold chance
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      have hw : 0 ≤ w a := MasterBernoulli.positive hp a ha
      have hi (j) (_ : j ∈ Finset.univ) : 0 ≤ I a j := ite_nonneg hw le_rfl
      by_cases hb : base a
      · rw [if_pos hb]
        by_cases hk : keep a
        · rw [if_pos ⟨hb,hk⟩]
          exact le_add_of_nonneg_right (Finset.sum_nonneg hi)
        obtain ⟨j,hj⟩ := cover a ha hb hk
        rw [if_neg (fun h => hk h.2), zero_add]
        have he : w a = I a j := (if_pos (And.intro hb hj)).symm
        exact he.trans_le (Finset.single_le_sum hi (Finset.mem_univ _))
      · rw [if_neg hb, if_neg (fun h => hb h.1), zero_add]
        exact Finset.sum_nonneg hi
    _ ≤ _ := by
      rw [Finset.sum_comm (s := M.powerset)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      refine le_trans (le_of_eq ?_) (hprice j)
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : base a ∧ bad j a <;> simp [I,w,h]

theorem rare_chance [Nonempty ι] (A : Band P) (event : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, event a → fits A a)
    (hf : ∀ a, event a → Nonempty (Failure A a)) :
    chance M P.p event ≤ Real.sqrt (cost A) := by
  unfold chance
  exact WordRange.rare (Finset.filter_subset event _)
    (fun a ha => ht a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    (fun a ha => hf a (Finset.mem_filter.mp ha).2)

/-- Simultaneous pure gap on all cuts. Only the numerical cost of
the bands is subtracted from the original probability. -/
theorem success [Nonempty ι] [Fintype κ] {A : κ → Band P} {bound H : ℕ}
    (hc : covers A bound H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a) :
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) ≤
      chance M P.p (fun a => base a ∧ gap P bound H a) := by
  refine remove P.prob base _ (fun j a => Nonempty (Failure (A j) a)) _
    (fun _ _ _ h => failure hc h) ?_
  intro j
  exact rare_chance (A j) _ (fun a ha h => ht a ha h.1 j) (fun _ h => h.2)

/-- Half-open bands with shared endpoints leave no rounding gap.
No monotonicity of the endpoints is needed. -/
theorem chain {n bound H : ℕ} (A : Fin n → Band P) (t : ℕ → ℕ)
    (ht : t 0 ≤ bound) (hh : H ≤ t n)
    (hlo : ∀ i, (A i).lo ≤ t i.val) (hhi : ∀ i, t (i.val+1) ≤ (A i).hi) :
    covers A bound H := by
  intro r hr hr'
  have step (k : ℕ) (hk : k ≤ n) (hu : r ≤ t k) : ∃ j, (A j).lo < r ∧ r ≤ (A j).hi := by
    induction k with
    | zero => exact False.elim ((not_lt_of_ge (hu.trans ht)) hr)
    | succ k ih =>
      by_cases h : r ≤ t k
      · exact ih (by omega) h
      · exact ⟨⟨k,hk⟩,(hlo ⟨k,hk⟩).trans_lt (lt_of_not_ge h),hu.trans (hhi ⟨k,hk⟩)⟩
  exact step n le_rfl (hr'.trans hh)

/-- A finite form using a common upper bound on the loss from each band. -/
theorem uniform [Nonempty ι] {n bound H : ℕ} {A : Fin n → Band P}
    (hc : covers A bound H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ j, cost (A j) ≤ ε ^ 2) :
    chance M P.p base - n * ε ≤ chance M P.p (fun a => base a ∧ gap P bound H a) := by
  refine le_trans (sub_le_sub le_rfl ?_) (success hc base ht)
  calc
    _ ≤ ∑ _j : Fin n, ε := Finset.sum_le_sum fun i _ =>
      (Real.sqrt_le_sqrt (h i)).trans_eq (Real.sqrt_sq he)
    _ = _ := by simp

end BPSW.WordGap

#check @BPSW.WordGap.failure
#check @BPSW.WordGap.remove
#check @BPSW.WordGap.rare_chance
#check @BPSW.WordGap.success
#check @BPSW.WordGap.chain
#check @BPSW.WordGap.uniform
#print axioms BPSW.WordGap.failure
#print axioms BPSW.WordGap.remove
#print axioms BPSW.WordGap.rare_chance
#print axioms BPSW.WordGap.success
#print axioms BPSW.WordGap.chain
#print axioms BPSW.WordGap.uniform
