import BPSW.CutoffPool

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffPool BPSW.PrimeStage BPSW.PrimeInput
open BPSW.PaidFamily BPSW.MasterCrt

namespace BPSW.CutoffPaid

variable {J Z n A X T B H W U P V : ℕ} {s : Menu J} {u : Supply X T Z X}
    {d : Scalars X T Z U B H W} (q : Batch u s d A n)

def count (d : Scalars X T Z U B H W) :=
  T + 4*(2^d.J + 12*d.J*T) + d.D

theorem size : modulusD q.result.o.g ≤ 8*X^(count d) := by
  obtain ⟨F,_,hF,hsub⟩ := q.result.paid
  have hf : F.card ≤ 4*(2^d.J + 12*d.J*T) := by
    change (F.card:ℝ) ≤ 4*((2:ℝ)^d.J+12*d.J*T) at hF
    exact_mod_cast hF
  have hl : (low T).card ≤ T := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Nat.card_Icc]
    omega
  have hm : (PoolRestrict.paid q.result.f).card ≤ T + 4*(2^d.J + 12*d.J*T) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hl hf))
  have hh : (PoolRestrict.paid q.result.o.g).card ≤ count d :=
    (Finset.card_le_card q.result.o.paid).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hm (q.result.width _ (q.result.o.sub q.result.o.old))))
  change ((supports q.result.o.g).A ∪ (supports q.result.o.g).B).card ≤ count d at hh
  rw [Finset.card_union_of_disjoint (supports q.result.o.g).disj] at hh
  have hx := (supports q.result.o.g).large
  exact (PaidModulus.size _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hh))

theorem avoids (hp : P = 1 ∨ P.Prime ∧ 2 < P)
    (h : ∀ i ∈ u.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1) :
    P.Coprime (modulusD q.result.o.g) ∧ P.Coprime (modulus q.result.o.g.S) := by
  rcases hp with rfl|⟨hp,ht⟩
  · exact ⟨Nat.coprime_one_left _,Nat.coprime_one_left _⟩
  exact PaidFamily.avoids _ hp ht.ne fun i hi =>
    (h i (sub q hi)).resolve_right (by omega)

def lowOrder (u : Supply X T Z X) (V : ℕ) :=
  ∀ i ∈ u.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ Z → (r ∣ i-1 ∨ r ∣ i+1) →
    2^(r-1).factorization 2 ∣ V

theorem power (ha : 2 ≤ A) (he : s.E q.k ∣ V) (hv : 0 < V) (h4 : 4 ∣ V)
    (h : lowOrder u V) :
    2^(Monoid.exponent (ZMod (modulusD q.result.o.g))ˣ).factorization 2 ∣ V := by
  refine PaidModulus.power _ hv h4 fun r hr => ?_
  rcases Finset.mem_union.mp hr with hr|hr
  · obtain ⟨ho,hp,i,hi,hd⟩ := (mem_pred _).mp hr
    exact h i (sub q hi) r hp ho ((u.smooth i (sub q hi) r hp hd).trans u.hz) (.inl hd)
  obtain ⟨ho,hp,_,i,hi,hd⟩ := (mem_succ _).mp hr
  by_cases hz : r ≤ Z
  · exact h i (sub q hi) r hp ho hz (.inr hd)
  have hi' := q.b.sub (q.result.sub (q.result.o.sub hi))
  have hr : r ∈ large Z X i := Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
      mem_high.mpr ⟨hp,lt_of_not_ge hz,u.cap i (sub q hi) r hp hd (lt_of_not_ge hz)⟩⟩
  exact (CutoffOrder.two ha (CutoffOrder.point (q.all i hi') hr)).trans he

end BPSW.CutoffPaid

#check @BPSW.CutoffPaid.size
#check @BPSW.CutoffPaid.avoids
#check @BPSW.CutoffPaid.power
#print axioms BPSW.CutoffPaid.size
#print axioms BPSW.CutoffPaid.avoids
#print axioms BPSW.CutoffPaid.power
