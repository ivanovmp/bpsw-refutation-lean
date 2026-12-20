import BPSW.CleanNeeds

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 920000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanScale

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

noncomputable def cap (d : Scalars X T Z U B H W) := d.target + d.target/8 + d.t

def exponent (s : Menu J) (V : ℕ) (k : Fin J) := 60*s.E k*V

structure Plan (d : Scalars X T Z U B H W) (v z : ℕ) where
  m : ℕ
  j : ℕ
  L : ℕ
  H : ℕ
  k : ℕ
  t : ℕ
  e : ℝ
  quota : ℝ
  N : ℕ
  width : ℕ
  lists : ℕ
  loss : ℕ
  p : ℝ
  ζ : ℝ
  ε : ℝ
  hz : 0 ≤ ζ
  hN : X^d.K ≤ 2^N
  quota_le : quota ≤ lists
  hs : ε ≤ (d.t:ℝ)
  he : 0 ≤ e
  scaleF : (d.t:ℝ)*(cap d * ζ) ≤ e^2
  hδ : ε ≤ (d.t:ℝ)*ζ
  power : (j:ℝ)^2*ε ≤ (d.t:ℝ)*ζ
  ht : 0 < t
  hH : t^d.K * X^(k-1) ≤ H
  hx : X ≤ z
  rough : (hi v)^2 ≤ z^width

structure At (a : Plan d v z) (s : Menu J) (V : ℕ) (i : Fin J) : Prop where
  hm : a.m ≤ 2^(s.n i)
  scale : (a.N:ℝ)^2 * ((s.E i:ℝ)^2 * a.ε) ≤ (d.t:ℝ)*a.ζ
  bounds : HitSieve.Bounds (CleanNeeds.ceiling d) (X^d.K) ((hi v)^2) a.width
    (s.E i) (exponent s V i) (cap d) a.p a.ε

theorem cap_eq (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t) :
    HitPaid.cap f (d.target/8) = cap d := by
  rw [HitPaid.cap,mass w,hf,cap]

theorem tags (v : ℕ) (a : ℕ) (ha : a ∈ primes v) : 1 < a ∧ a ≤ hi v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
  exact ⟨lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 2)) hl,hu⟩

theorem positive (v : ℕ) : 0 < hi v := Nat.one_le_pow _ _ (by decide : 0 < 2)

theorem shrink {d₀ d₁ Y k E M : ℕ} {u p ε : ℝ} (hd : 0 < d₀) (hx : 0 < X)
    (hy : 0 < Y) (hle : d₀ ≤ d₁) (b : HitSieve.Bounds d₁ X Y k E M u p ε) :
    HitSieve.Bounds d₀ X Y k E M u p ε := by
  refine ⟨b.hp,b.hp1,b.hA,b.hE,b.he,b.half,b.coll,lt_of_le_of_lt ?_ b.hlog⟩
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hle))
    (by norm_num))) (by positivity)

noncomputable def scale (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t)
    (a : Plan d v z) (h : At a s V w.q.k) (hz : 1 < z)
    (hn : a.lists ≤ (primes v).card) :
    HitUniform.Scale f (rep (primes v) z) (primes v) a.m a.j a.L a.H a.k a.t
      a.e a.quota (d.target/8) where
  E := s.E w.q.k
  A := exponent s V w.q.k
  N := a.N
  Y := (hi v)^2
  width := a.width
  n := a.lists
  z := a.loss
  p := a.p
  ζ := a.ζ
  ε := a.ε
  hz := a.hz
  hm := fun i hi hu => s.small _ i hi (hu.trans h.hm)
  hA := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  paid := CleanBatch.power w
  hN := a.hN
  hn := hn
  quota_le := a.quota_le
  hs := by rw [hf]; exact a.hs
  he := a.he
  scaleF := by rw [hf,cap_eq w f hf]; exact a.scaleF
  hδ := by rw [hf]; exact a.hδ
  power := by rw [hf]; exact a.power
  scale := by rw [hf]; exact h.scale
  ht := a.ht
  hH := a.hH
  hY := pow_pos (positive v) _
  bounds := by
    rw [cap_eq w f hf]
    exact shrink (PaidModulus.positive _) (pow_pos (d.hH.trans_le d.hX) _)
      (pow_pos (positive v) _) (CutoffPaid.size w.q) h.bounds
  rough := SieveRough.rough (SieveRough.data (positive v) (tags v) hz a.rough)
  lift := by
    intro b _ i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact SieveRough.lift _ _ ((pool w).prime x) (((pool w).hx x).trans a.hx)

end BPSW.CleanScale

#check @BPSW.CleanScale.cap_eq
#check @BPSW.CleanScale.tags
#check @BPSW.CleanScale.positive
#check @BPSW.CleanScale.shrink
#check @BPSW.CleanScale.scale
#print axioms BPSW.CleanScale.cap_eq
#print axioms BPSW.CleanScale.tags
#print axioms BPSW.CleanScale.positive
#print axioms BPSW.CleanScale.shrink
#print axioms BPSW.CleanScale.scale
