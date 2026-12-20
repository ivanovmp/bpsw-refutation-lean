import BPSW.BoxPrime
import BPSW.CleanClosure

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.CutoffMenu BPSW.PrimeStage

namespace BPSW.BoxClosure

structure Frame {J : ℕ} (u : Menu J) (A D D₀ v j X T Z U K : ℕ) (ε N : ℝ) where
  B : ℕ
  H : ℕ
  W : ℕ
  n : ℕ
  a : ℕ
  k : ℕ
  Y : ℝ
  d : Scalars X T Z U B H W
  width : d.D = D
  hy : 1 < Y
  hx : Y ≤ (X:ℝ)/Z
  hl : u.L^2 ≤ Z
  hk : 0 < k
  hw : (2^k)^(2^k)*X^2 ≤ W^k
  hh : H < B^n
  room : X ≤ H * T^K
  mass : CleanSupply.feeAll X D₀ Z (2^a) Y +
    CutoffCarrier.feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ N
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test d u A (2^a) v j i)

theorem input {J A D D₀ v j X T Z U K : ℕ} {u : Menu J} {ε N : ℝ}
    (f : Frame u A D D₀ v j X T Z U K ε N)
    (h : ∀ H : ℕ, X ≤ H*T^K →
      ∃ r : CleanSupply.Raw X T Z U H, N ≤ (r.I.card:ℝ)) :
    Nonempty (CleanClosure.Input u A D D₀ v j ε) := by
  obtain ⟨r,hr⟩ := h f.H f.room
  exact ⟨⟨X,T,Z,U,f.B,f.H,f.W,f.n,f.a,f.k,f.Y,f.d,f.width,f.hy,f.hx,f.hl,f.hk,f.hw,f.hh,
    r,f.mass.trans hr,f.tests⟩⟩

open BPSW.BoxDyadic BPSW.BoxPrime

def PrimeMass : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ᶠ s : ℕ in atTop, ∃ᶠ m : ℕ in atTop, Lower c s m

def Sizes (d K s : ℕ) (δ : ℝ) : Prop :=
  ∃ A D D₀ : ℕ, ∃ ε : ℝ, 2 ≤ A ∧ 16 ≤ D₀ ∧ 0 < ε ∧
    ∀ J : ℕ, 0 < J → ∃ t : ℕ, ∀ u : Menu J, (∀ i, t ≤ u.n i) →
      ∃ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ v : ℕ, m ≤ v ∧
        Nonempty (Frame u A D D₀ v j (X s m+1) (T s m) (Z s d m) (B s m) K ε
          (δ * X s m/bits s m))

def Numerical : Prop := ∃ᶠ d : ℕ in atTop, ∃ K : ℕ,
    ∃ᶠ s : ℕ in atTop, Parameters s d ∧ ∀ δ : ℝ, 0 < δ → Sizes d K s δ

theorem not_correct_ss (h : PrimeMass) (hn : Numerical) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  obtain ⟨c,hc,hp⟩ := h
  obtain ⟨d₀,hd₀⟩ := BoxRate.small c hc
  obtain ⟨d,⟨K,hK⟩,hd⟩ := (hn.and_eventually (eventually_ge_atTop d₀)).exists
  obtain ⟨s₀,hs₀⟩ := hd₀ d hd K
  obtain ⟨s,⟨p,hδ⟩,hm,hs⟩ := (hK.and_eventually (hp.and (eventually_ge_atTop s₀))).exists
  have ht : 100 ≤ s := by have := p.big; have := p.wide; omega
  obtain ⟨A,D,D₀,ε,ha,hD,hε,hw⟩ := hδ _ (eta_pos ht hc)
  apply CleanClosure.not_correct_ss ha D hD hε
  intro J hJ
  obtain ⟨t,hu⟩ := hw J hJ
  refine ⟨t,?_⟩
  intro u htu
  obtain ⟨j,hj⟩ := hu u htu
  refine ⟨j,frequently_atTop.mpr ?_⟩
  intro M
  obtain ⟨m,hl,hr,⟨v,hv,⟨f⟩⟩,hM⟩ :=
    (hm.and_eventually ((BoxPrime.eventual p hc (hs₀ s hs)).and
      (hj.and (eventually_ge_atTop M)))).exists
  exact ⟨v,hM.trans hv,input f (hr hl)⟩

end BPSW.BoxClosure

#check @BPSW.BoxClosure.input
#check @BPSW.BoxClosure.not_correct_ss
#print axioms BPSW.BoxClosure.input
#print axioms BPSW.BoxClosure.not_correct_ss
