import BPSW.SieveWindowQuota
import BPSW.SieveLowPrice
import BPSW.SieveReady

set_option Elab.async false
set_option exponentiation.threshold 50000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SieveDyadic BPSW.SieveRadix BPSW.SievePolynomial
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SieveMean BPSW.SieveSample
open BPSW.HitDesign BPSW.MasterAverage

namespace BPSW.SieveConfigured

theorem supply {D : ℕ} (hD : 16 ≤ D) (j : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∃ P : ℕ, (P = 1 ∨ P.Prime ∧ D < P) ∧ P ≤ cut v ∧
    ∀ {ι : Type*} [Fintype ι] {d z E L n : ℕ} {B : ℝ} (G : Pool ι d) [NeZero d] (A : ℕ),
    1 < z → z^441 ≤ radix v → d^4 ≤ cut v → G.X ≤ lo v → G.K ≤ v^9 → v^30 ≤ G.z →
    P.Coprime d → P.Coprime (modulus G.S) → d.Coprime (modulus G.S) → SievePaid.small ∣ d →
    (P*d^2) * G.X^G.K * max (z^441) G.X ≤ (hi v)^j →
    0 < L → 0 < B →
    (∀ Q ⊆ G.S, Q.card ≤ G.K →
      ((L^2 * Nat.card {y : U (modulus Q) // y^E = 1} : ℕ):ℝ) ≤ B) →
    ((n:ℝ) + 2*((hi v:ℝ)+1)/z) * ((d:ℝ)^2*B) * (v:ℝ)^30 ≤ lo v →
    (d:ℝ)^2 * B * P * (v:ℝ)^30 ≤ radix v →
    99/100 ≤ chance G.S G.p (event G (tags (lo v) (hi v)) z E A L n (hi v)) := by
  obtain ⟨B₀,hB⟩ := SieveChoice.choose D
  obtain ⟨T₀,hT⟩ := SieveReady.supply
  filter_upwards [eventually_ge_atTop 20000,eventually_ge_atTop B₀,eventually_ge_atTop T₀,
    SieveShift.input,SieveLowPrice.bound,SievePolynomial.shape (200*j),dominates 1 9]
    with v hv hB' hT' hinput hcost hpoly h9
  obtain ⟨ht,h0,_,hy,hmid,h8⟩ := SieveRadix.shape hv
  have hw : 0 < cut v := by unfold cut; positivity
  have hwt : cut v ≤ top v := le_self_pow₀ hw (by decide : (4:ℕ) ≠ 0)
  have hv9 : v^9 ≤ cut v := by
    rw [one_mul] at h9
    unfold cut
    exact_mod_cast h9
  have hvc : v ≤ cut v := (le_self_pow₀ (by omega : 1 ≤ v) (by decide : (9:ℕ) ≠ 0)).trans hv9
  obtain ⟨P,T,except,s⟩ := hB (top v) (hB'.trans (hvc.trans hwt)) (cut v) hwt
  obtain ⟨hP,hp,ht',_⟩ := SieveReady.range s hw (by simp : (0:ℕ)^4 ≤ cut v)
  refine ⟨P,hP,hp,?_⟩
  intro ι _ d z E L n B G _ A hz hZ hd hX hk hx hpd hpq hdq hpaid hn hl hb hiq hsize hindex
  haveI : NeZero P := ⟨by rcases hP with h|h <;> omega⟩
  have hrad := hwt.trans ht
  have hbr : 1 ≤ radix v := hw.trans_le hrad
  have hbl := (le_self_pow₀ hbr (by decide : (10000:ℕ) ≠ 0)).trans h0
  have hcl := hrad.trans hbl
  have hzl := (le_self_pow₀ hz.le (by decide : (441:ℕ) ≠ 0)).trans (hZ.trans hbl)
  have hdl := (le_self_pow₀ (NeZero.pos d) (by decide : (4:ℕ) ≠ 0)).trans (hd.trans hcl)
  have hh := hpoly hz hzl hk
  have hN : (hi v)^j ≤ ((radix v)^100)^(2*(200*j)) := by
    rw [← pow_mul,show 100*(2*(200*j)) = 40000*j by omega,pow_mul]
    exact Nat.pow_le_pow_left hy _
  have hδ : SieveLow.cost (axis v) (SieveDyadic.width v) (level v) (deg v) (top v) ≤
      1/(cut v:ℝ)^15 := by
    unfold cut
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm v 15]
    exact hcost
  obtain ⟨c,hc⟩ := SieveBudget.bound hh ht' s.upper
    (SieveReady.range s hw hd).2.2.2 hZ hN hδ
  have hquota := SieveWindowQuota.bound hv hz hzl hk hx (hk.trans (hv9.trans hrad))
    hZ (NeZero.pos d) hb hsize hindex
  have hU : (radix v ^ 1000)^2 ≤ lo v := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hbr (by decide : 1000*2 ≤ 10000)).trans h0
  have ha := (SieveShift.shifts (by omega : 1000 ≤ v)).2.2.2.2
  have hvp : 0 < v := by omega
  exact hT G A s hinput (hT'.trans (hvc.trans (hcl.trans hmid))) hmid h8 (centre v)
    ha hD hz hpd hpq hdq hpaid hX hzl (hp.trans hcl) hdl hn (by positivity)
    (by unfold tol; positivity) (hw.trans_le ht') (by positivity) hU le_rfl c hc hl hiq hquota

end BPSW.SieveConfigured

#check @BPSW.SieveConfigured.supply
#print axioms BPSW.SieveConfigured.supply
