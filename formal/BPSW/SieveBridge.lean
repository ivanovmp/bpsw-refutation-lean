import BPSW.SieveBridgeCount
import BPSW.SieveTorsion

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveMean
open BPSW.MasterCrt BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample

namespace BPSW.SieveBridge

variable {ι : Type*} [Fintype ι] {d v j P z E L n c : ℕ}

noncomputable abbrev primes (v : ℕ) := tags (lo v) (hi v)

def index (L c K : ℕ) := L^2 * c^K
def units (d L c K v : ℕ) := d^2 * index L c K * v^30

structure Needs (G : Pool ι d) (v j P z E L n c : ℕ) : Prop where
  hz : 1 < z
  hZ : z^441 ≤ radix v
  hd : d^4 ≤ cut v
  hX : G.X ≤ lo v
  hk : G.K ≤ v^9
  hx : v^30 ≤ G.z
  hpd : P.Coprime d
  hpq : P.Coprime (modulus G.S)
  disj : ∀ p ∈ G.S, ¬p ∣ d
  ambient : G.X^G.K ≤ (hi v)^j
  hl : 0 < L
  hc : 0 < c
  torsion : ∀ p ∈ G.S, Nat.gcd (p-1) E ≤ c
  size : 2*n*units d L c G.K v ≤ lo v
  rough : 8*hi v*units d L c G.K v ≤ z*lo v

theorem tag_count {G : Pool ι d} [NeZero d] (h : Needs G v j P z E L n c)
    (hv : 0 < v) (hT : lo v ≤ (primes v).card * v^30) : n ≤ (primes v).card := by
  have hnz : 0 < index L c G.K := Nat.mul_pos (pow_pos h.hl _) (pow_pos h.hc _)
  have he : n ≤ 2*n*(d^2 * index L c G.K) :=
    (by omega : n ≤ 2*n).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos
      (pow_pos (NeZero.pos d) _) hnz))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hv 30)
  exact (Nat.mul_le_mul_right _ he).trans (by rw [mul_assoc (2*n)]; exact h.size.trans hT)

theorem index_le {G : Pool ι d} (h : Needs G v j P z E L n c)
    (Q : Finset ℕ) (hq : Q ⊆ G.S) (hk : Q.card ≤ G.K) :
    L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} ≤ index L c G.K := by
  refine Nat.mul_le_mul_left _ ((SieveTorsion.bound (fun p hp => G.highPrime p
    (hq hp)) E).trans ?_)
  calc
    _ ≤ ∏ _p ∈ Q, c := Finset.prod_le_prod' fun p hp => h.torsion p (hq hp)
    _ ≤ c^G.K := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right h.hc hk

universe u

def Law (v j P : ℕ) : Prop :=
  ∀ {ι : Type u} [Fintype ι] {d z E L n c : ℕ} (G : Pool ι d) [NeZero d] (A : ℕ),
    SievePaid.small ∣ d → Needs G v j P z E L n c →
    99/100 ≤ chance G.S G.p (event G (primes v) z E A L n (hi v))

theorem supply {D : ℕ} (hD : 16 ≤ D) (j : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∃ P : ℕ, (P = 1 ∨ P.Prime ∧ D < P) ∧ P ≤ cut v ∧ Law.{u} v j P := by
  filter_upwards [SieveConfigured.supply.{u} hD (1+j+1),eventually_ge_atTop 20000]
    with v hs hv
  obtain ⟨P,hP,hp,hs⟩ := hs
  refine ⟨P,hP,hp,?_⟩
  intro ι _ d z E L n c G _ A hpaid h
  obtain ⟨ht,h0,_,_,hm,h8⟩ := SieveRadix.shape hv
  have hw : 0 < cut v := by unfold cut; positivity
  have hp2 := (Nat.pow_le_pow_left hp 2).trans
    ((Nat.pow_le_pow_right hw (by decide : 2 ≤ 4)).trans ht)
  have hpos : 0 < lo v := by unfold lo; positivity
  have hxy := hm.trans ((by omega : mid v ≤ 8*mid v).trans h8)
  have hnz : 0 < index L c G.K := Nat.mul_pos (pow_pos h.hl _) (pow_pos h.hc _)
  obtain ⟨h1,h2⟩ := SieveBridgeCount.quotas hpos hxy h.hz hp2 h.hZ h.size h.rough
  have hbr : 1 ≤ radix v := (Nat.one_le_pow 4 (cut v) hw).trans ht
  have hb := ((le_self_pow₀ hbr (by decide : (10000:ℕ) ≠ 0)).trans h0).trans hxy
  have hdx : d^2 ≤ cut v := (Nat.pow_le_pow_right (NeZero.pos d)
    (by decide : 2 ≤ 4)).trans h.hd
  have hpd : P*d^2 ≤ hi v := (Nat.mul_le_mul hp hdx).trans (by
    rw [← sq]
    exact (Nat.pow_le_pow_right hw (by decide : 2 ≤ 4)).trans (ht.trans hb))
  have hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ (hi v)^(1+j+1) := by
    rw [pow_succ (hi v) (1+j),pow_add (hi v) 1 j,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpd h.ambient)
      (max_le (h.hZ.trans hb) (h.hX.trans hxy))
  have hdq : d.Coprime (modulus G.S) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((G.highPrime p hp).coprime_iff_not_dvd.mpr (h.disj p hp)).symm
  refine hs (B := (index L c G.K:ℝ)) G A h.hz h.hZ h.hd h.hX h.hk h.hx h.hpd h.hpq
    hdq hpaid hn h.hl (by positivity) (fun Q hQ hk => Nat.cast_le.mpr (index_le h Q hQ hk)) ?_ ?_
  · unfold units at h1
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← mul_assoc] at h1
    exact h1
  · have hh : (units d L c G.K v:ℝ)*P ≤ radix v := by exact_mod_cast h2
    unfold units at hh
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hh
    exact le_trans (le_of_eq (by ring)) hh

end BPSW.SieveBridge

#check @BPSW.SieveBridge.tag_count
#check @BPSW.SieveBridge.index_le
#check @BPSW.SieveBridge.supply
#print axioms BPSW.SieveBridge.tag_count
#print axioms BPSW.SieveBridge.index_le
#print axioms BPSW.SieveBridge.supply
