import BPSW.SieveLow
import BPSW.SieveQuota
import BPSW.SieveMass

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMain
open BPSW.SieveRaw BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample
open BPSW.SieveBands BPSW.SieveMean BPSW.SievePoint BPSW.SieveChoice
open BPSW.SieveProfile

namespace BPSW.SieveReady

variable {ι : Type*} [Fintype ι] {d P z N E L n Y Y₀ F R k u D W T m : ℕ}
    {e t a H K B : ℝ} {except : Packet → Prop}

theorem mask (s : Plan D W R P T except) (hD : 16 ≤ D) :
    ∃ C : Finset (U P), Balanced C except := by
  rcases s.mode with ⟨_,rfl,rfl⟩|⟨_,hp,hp',_,q,χ,hq,hc,hi,hχ,rfl⟩
  · exact ⟨_,SieveRaw.trivial⟩
  · letI : Fact P.Prime := ⟨hp⟩
    letI : NeZero q := ⟨hq.ne'⟩
    exact single (by omega) hc χ hi hχ

theorem packets_bound (s : Plan D W R P T except) (h : SieveLow.Input a H K m R Y₀ Y)
    (j : ℕ) (i : Packet) (hi : i ∈ packets j T except) :
    ‖weighted Y₀ Y (shape a (m+1)) i‖ ≤ SieveLow.cost a H K m R := by
  obtain ⟨⟨hq,ht⟩,_,hχ,he⟩ := SieveBands.mem.mp hi
  exact SieveLow.bound h s i.2 hq ht hχ he

theorem range (s : Plan D W (W^4) P T except) (hw : 0 < W) (hd : d^4 ≤ W) :
    (P = 1 ∨ P.Prime ∧ D < P) ∧ P ≤ W ∧ W ≤ T ∧ (P*d^2)^2 ≤ T := by
  rw [mul_pow,← pow_mul]
  have h (i j : ℕ) (h : i ≤ j) := Nat.pow_le_pow_right hw h
  rcases s.mode with ⟨rfl,rfl,_⟩|⟨rfl,hp,hD,hP,_⟩
  · exact ⟨.inl rfl,hw,le_rfl,by simpa using hd⟩
  · refine ⟨.inr ⟨hp,hD⟩,hP,by simpa using h 1 4 (by decide),?_⟩
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hP 2) hd).trans
      ((pow_succ W 2).symm.le.trans (h 3 4 (by decide)))

theorem supply : ∃ T₀ : ℕ, ∀ {ι : Type*} [Fintype ι]
    {d P z N E L n Y Y₀ F R k u D W T m V : ℕ}
    {e t a H K B : ℝ} {except : Packet → Prop} (G : Pool ι d) [NeZero d] [NeZero P] (A : ℕ)
    (_s : Plan D W R P T except) (_h : SieveLow.Input a H K m R Y₀ Y)
    (_ : T₀ ≤ V) (_ : Y₀ ≤ V) (_ : 8*V ≤ Y) (_ : Real.exp a = V)
    (_ : ((m+1:ℕ):ℝ) * Real.log 8 ≤ a/2) (_ : 16 ≤ D) (_ : 1 < z)
    (_ : P.Coprime d) (_ : P.Coprime (modulus G.S)) (_ : d.Coprime (modulus G.S))
    (_ : SievePaid.small ∣ d) (_ : G.X ≤ Y₀) (_ : z ≤ Y₀) (_ : P ≤ Y₀) (_ : d ≤ Y₀)
    (_ : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (_ : 0 < e) (_ : 0 < t) (_ : 0 < T) (_ : 0 < u) (_ : u^2 ≤ Y₀) (_ : Y ≤ 2^k)
    (c : Cover Y F N)
    (_ : SieveSmall.cap (P*d^2) T (SieveLow.cost a H K m R + error k Y₀ Y)
      (SieveMean.cost k u Y₀ Y F) ((factor z + G.K) / t) +
      high c (P*d^2) (z^441) Y₀ (height Y) e ≤ 1/100)
    (_ : 0 < L)
    (_ : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      ((L^2 * Nat.card {y : U (modulus Q) // y^E = 1} : ℕ):ℝ) ≤ B)
    (_ : SieveQuota.Bounds P d z G.K G.z n Y B e t (height Y / Y₀)),
    99/100 ≤ chance G.S G.p (event G (tags Y₀ Y) z E A L n Y) := by
  obtain ⟨T₀,hT⟩ := SieveMass.mass
  refine ⟨T₀,?_⟩
  intro ι _ d P z N E L n Y Y₀ F R k u D W T m V e t a H K B except G _ _ A s h hv hl hh ha hm hD hz hpd hpq hdq hpaid hX hZ hp hd hn he ht hR hu
    hu' hk c hcost hL hi hBounds
  obtain ⟨C,hc⟩ := mask s hD
  have hP : P = 1 ∨ P.Prime := s.mode.imp (fun h => h.2.1) (fun h => h.2.1)
  have hy : Y₀ ≤ Y := by omega
  refine SievePoint.supply G A hz hP hpd hpq hdq hpaid hX hZ hp hd hc hn he ht hR
    (SieveLow.nonneg h s.small) hu hu' hy hk (fun n _ => good h.pos (m+1) n)
    (peak h.pos (Nat.succ_pos m) _ _) c (packets_bound s h _) hcost ?_
  intro Q hQ hj
  have hq : NeZero (modulus Q) :=
    ⟨(MasterLaw.squarefree (fun p h => G.highPrime p (hQ h))).ne_zero⟩
  exact SieveQuota.terms hz hc he.le (hT hv hl hh h.pos ha hm) hL hq (hi Q hQ hj) hBounds

end BPSW.SieveReady

#check @BPSW.SieveReady.mask
#check @BPSW.SieveReady.packets_bound
#check @BPSW.SieveReady.range
#check @BPSW.SieveReady.supply
#print axioms BPSW.SieveReady.mask
#print axioms BPSW.SieveReady.packets_bound
#print axioms BPSW.SieveReady.range
#print axioms BPSW.SieveReady.supply
