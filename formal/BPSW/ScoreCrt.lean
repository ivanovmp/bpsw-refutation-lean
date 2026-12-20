import BPSW.ScoreEstimate

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve

namespace BPSW.ScoreCrt

variable {F V R : Finset ℕ} {w : ℕ → ℝ} {m q b d : ℕ} {E : ℝ}

noncomputable def avg (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  (∑ u ∈ F with u.Coprime d, w u) / (d.totient:ℝ)

def Dist (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (E : ℝ) :=
  ∀ b : ℕ, b.Coprime d → |(∑ u ∈ F with d ∣ u+b, w u) - avg F w d| ≤ E

noncomputable def half (R : Finset ℕ) (q : ℕ) : ℝ := if q ∈ R then 1/2 else 0
noncomputable def cost (R V : Finset ℕ) := ∏ q ∈ V, (1 + half R q)

noncomputable def side (F : Finset ℕ) (w : ℕ → ℝ) (R V : Finset ℕ) (m b : ℕ) :=
  ∑ u ∈ F with m ∣ u+b, w u * ∏ q ∈ V, hit R (u+1) q

theorem pair (hc : m.Coprime q) (hb : b.Coprime m) {a : ℕ} (ha : a.Coprime q) :
    ∃ c : ℕ, c.Coprime (m*q) ∧ ∀ u : ℕ, m*q ∣ u+c ↔ m ∣ u+b ∧ q ∣ u+a := by
  obtain ⟨c,hm,hq⟩ := Nat.chineseRemainder hc b a
  refine ⟨c,Nat.coprime_mul_iff_right.mpr ⟨hm.gcd_eq.trans hb,hq.gcd_eq.trans ha⟩,?_⟩
  intro u
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_and_modEq_iff_modEq_mul hc,
    Nat.modEq_zero_iff_dvd,Nat.modEq_zero_iff_dvd]
  exact and_congr ((hm.add_left u).dvd_iff dvd_rfl) ((hq.add_left u).dvd_iff dvd_rfl)

private theorem add_prime (R : Finset ℕ) (hn : q ∉ V) {c e : ℕ}
    (h1 : ∀ u : ℕ, m*q ∣ u+c ↔ m ∣ u+b ∧ q ∣ u+1)
    (h2 : ∀ u : ℕ, m*q ∣ u+e ↔ m ∣ u+b ∧ q ∣ u+2) :
    side F w R (insert q V) m b =
      side F w R V (m*q) c + half R q * side F w R V (m*q) e := by
  simp only [side,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.prod_insert hn,h1,h2,hit,half,show u+1+1 = u+2 by rfl]
  by_cases hm : m ∣ u+b
  · simp only [hm,ite_true,true_and]
    by_cases hr : q ∈ R <;> by_cases hj : q ∣ u+2 <;> simp [hr,hj]
    split <;> ring
  simp [hm]

private theorem combine {x y A B e : ℝ} (he : 0 ≤ e)
    (hx : |x - A| ≤ B) (hy : |y - A| ≤ B) :
    |x + e*y - (1+e)*A| ≤ (1+e)*B := by
  rw [show x+e*y-(1+e)*A = (x-A)+e*(y-A) by ring,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hy he

theorem expand (R : Finset ℕ) (hp : Primes V) (hs : ∀ q ∈ V, 5 ≤ q)
    (hc : ∀ q ∈ V, m.Coprime q) (hb : b.Coprime m)
    (hd : d = m * modulus V) (h : Dist F w d E) :
    |side F w R V m b - cost R V * avg F w d| ≤ cost R V * E := by
  induction V using Finset.induction_on generalizing m b with
  | empty =>
    simp [modulus] at hd
    subst d
    simpa [side,cost] using h b hb
  | @insert q V hn ih =>
    have hq := Finset.mem_insert_self q V
    have hu := hp q hq
    have h5 := hs q hq
    have ht (r) (hr : r ∈ V) : r ∈ insert q V := Finset.mem_insert_of_mem hr
    have hd' : d = m*q * modulus V := by
      rw [hd,modulus,Finset.prod_insert hn,mul_assoc]
    have hc' (r) (hr : r ∈ V) : (m*q).Coprime r := by
      refine Nat.coprime_mul_iff_left.mpr ⟨hc r (ht r hr),?_⟩
      exact (Nat.coprime_primes hu (hp r (ht r hr))).mpr (fun he => hn (he.symm ▸ hr))
    have ih' (c) (hh : Nat.Coprime c (m*q)) :=
      ih (fun r hr => hp r (ht r hr)) (fun r hr => hs r (ht r hr)) hc' hh hd'
    have htwo : Nat.Coprime 2 q :=
      (hu.coprime_iff_not_dvd.mpr (fun he => by
        have := Nat.le_of_dvd (by decide : 0 < 2) he
        omega)).symm
    obtain ⟨c,hc1,h1⟩ := pair (hc _ hq) hb (Nat.coprime_one_left q)
    obtain ⟨e,he,h2⟩ := pair (hc _ hq) hb htwo
    rw [add_prime R hn h1 h2,show cost R (insert q V) = (1+half R q)*cost R V by
      rw [cost,Finset.prod_insert hn]; rfl,mul_assoc,mul_assoc]
    exact combine (by unfold half; split <;> norm_num) (ih' c hc1) (ih' e he)

end BPSW.ScoreCrt

#check @BPSW.ScoreCrt.pair
#check @BPSW.ScoreCrt.expand
#print axioms BPSW.ScoreCrt.pair
#print axioms BPSW.ScoreCrt.expand
