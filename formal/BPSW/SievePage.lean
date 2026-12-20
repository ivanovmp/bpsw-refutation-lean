import BPSW.SievePole
import BPSW.SieveCross

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped Classical
open DirichletCharacter BPSW.SieveZero

namespace BPSW.SievePage

abbrev Family := Σ n : ℕ, DirichletCharacter ℂ n

def Exceptional (R : ℕ) (a : ℝ) (i : Family) : Prop :=
  1 < i.1 ∧ i.1 ≤ R ∧ i.2.IsPrimitive ∧
    ∃ _ : NeZero i.1, Near (LFunction i.2) a

structure Single (R : ℕ) (a : ℝ) : Prop where
  quadratic : ∀ i, Exceptional R a i → i.2 ^ 2 = 1
  unique : ∀ i j, Exceptional R a i → Exceptional R a j → i = j

structure Small (a : ℝ) : Prop where
  pos : 0 < a
  size : a ≤ 1/100
  zeta : a * ‖riemannZeta (center a)‖ ≤ 2
  score_le : -(11/10) ≤ score riemannZeta a

theorem small : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε → Small a := by
  obtain ⟨ε,hε,h⟩ := SievePole.radius
  refine ⟨min ε (1/100),by positivity,?_⟩
  intro a ha hl
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  exact ⟨ha,h2.le,h a ha h1 |>.1,h a ha h1 |>.2⟩

variable {a K d : ℝ} {R q : ℕ}

private theorem sufficient (ha : Small a) (h : 16*q ≤ a * Real.exp K) :
    8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K := by
  apply le_of_mul_le_mul_left _ ha.pos
  have hh := mul_le_mul_of_nonneg_left ha.zeta (by positivity : 0 ≤ (8:ℝ)*q)
  linarith only [hh,h]

private theorem uniform [NeZero q] (ha : Small a) (hK : 0 < K) (hsize : 4000*a*K ≤ 1)
    (h : 16*(R:ℝ)^2 ≤ a * Real.exp K) (hq : q ≤ R^2)
    {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) : Test (LFunction χ) a := by
  refine SieveLocal.test hn ha.pos ha.size hK (sufficient ha (le_trans ?_ h)) hsize
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by norm_num)

private theorem nonprincipal [NeZero q] {χ : DirichletCharacter ℂ q}
    (hi : χ.IsPrimitive) (hq : 1 < q) : χ ≠ 1 :=
  fun h => hq.ne' (hi.symm.trans (eq_one_iff_conductor_eq_one.mp h))

theorem single (ha : Small a) (hK : 0 < K) (hsize : 4000*a*K ≤ 1)
    (h : 16*(R:ℝ)^2 ≤ a * Real.exp K) : Single R a := by
  have hr : R ≤ R^2 := by rw [pow_two]; nlinarith
  have hc : ∀ i, Exceptional R a i → i.2^2 = 1 := by
    rintro ⟨q,χ⟩ ⟨hq,hR,hi,hne,hz⟩
    change χ^2 = 1
    by_contra ht
    exact SieveZero.nonreal (uniform ha hK hsize h (hR.trans hr) (nonprincipal hi hq))
      (uniform ha hK hsize h (hR.trans hr) ht) ha.score_le (SieveTwist.three χ ha.pos) hz
  refine ⟨hc,?_⟩
  rintro ⟨m,χ⟩ ⟨n,ψ⟩ hχ hψ
  have h2 := hc _ hχ
  obtain ⟨hm,hmR,hmi,hme,hmz⟩ := hχ
  obtain ⟨hn,hnR,hni,hne,hnz⟩ := hψ
  change NeZero m at hme
  change NeZero n at hne
  change m ≤ R at hmR
  change n ≤ R at hnR
  have hmn : m*n ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul hmR hnR
  by_contra hdiff
  obtain ⟨ξ,ht,he⟩ := SieveCross.cross χ ψ hmi hni h2 hdiff
  exact SieveZero.unique (uniform ha hK hsize h (hmR.trans hr) (nonprincipal hmi hm))
    (uniform ha hK hsize h (hnR.trans hr) (nonprincipal hni hn))
    (uniform ha hK hsize h hmn ht) ha.score_le (SieveTwist.four χ ψ ξ ha.pos h2 he) hmz hnz

theorem moment (ha : Small a) (hd : Small d) (hd' : d ≤ a/200)
    (hK : 0 < K) (h : 16*(R:ℝ) ≤ d * Real.exp K)
    [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hR : q ≤ R) (hi : χ.IsPrimitive)
    (hgood : ¬Exceptional R a ⟨q,χ⟩) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (a/400)^(m+1) := by
  have hp := ha.pos
  have hs := ha.size
  have hd0 := hd.size
  rw [show a/400 = a/200/2 by ring]
  exact SieveLocal.moment (nonprincipal hi hq)
    (fun hz => hgood ⟨hq,hR,hi,inferInstance,hz⟩)
    hd.pos (by linarith) (by positivity) (by linarith) (by linarith) hK
    (sufficient hd ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hR) (by norm_num : (0:ℝ) ≤ 16)).trans h)) m

end BPSW.SievePage

#check @BPSW.SievePage.small
#check @BPSW.SievePage.single
#check @BPSW.SievePage.moment
#print axioms BPSW.SievePage.small
#print axioms BPSW.SievePage.single
#print axioms BPSW.SievePage.moment
