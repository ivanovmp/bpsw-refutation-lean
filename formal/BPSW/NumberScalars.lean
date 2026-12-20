import BPSW.NumberSample
import BPSW.NumberEnergy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberScalars

open BPSW.NumberOverlap BPSW.NumberRisk BPSW.NumberSample BPSW.NumberOuter

variable {s d r m F R M : ℕ}

def amount (d : ℕ) := 4*amp (width d)*(width d+1)

def Constant (s d R M : ℕ) : Prop :=
  0 < M ∧ 200*(2*NumberEnergy.C s d R+2*width d+1)*(amp (width d):ℝ)^2 ≤ M

theorem exists_constant (s d R : ℕ) : ∃ M : ℕ, Constant s d R M := by
  obtain ⟨M,h⟩ := exists_nat_gt
    (200*(2*NumberEnergy.C s d R+2*width d+1)*(amp (width d):ℝ)^2)
  have := NumberEnergy.positive s d R
  exact ⟨M,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) h),h.le⟩

structure Shape (F R M b l q : ℕ) (u : Numbers s d r m) : Prop where
  pool : u.N = N s R m
  D : u.D = width d
  a : u.a = (↑(amp (width d)*size s F m:ℕ):ℝ)
  h : u.h = 2*bits s m
  target : u.target = (↑(W s m^r:ℕ):ℝ)
  K : u.K = amount d*size s F m
  degree_eq : u.degree = degree (width d) (size s F m) (W s m^r)
  mix : u.s = b
  freq : u.m = l
  top : u.qmax = q
  V : u.V = 2^(M*(size s F m)^2)
  G : u.G = payment s d R m
  t : u.t = W s m^r
  J : u.J = s
  j : u.j = bits s m
  Y : u.Y = W s m

theorem build (p : Good s d r) (hr : 1000 ≤ r) (hf : 0 < F) (hR : 0 < R)
    (hM : Constant s d R M) : ∀ᶠ m : ℕ in atTop,
      ∀ b l q : ℕ, ∃ u : Numbers s d r m, Shape F R M b l q u := by
  have hp := p.toParameters
  filter_upwards [NumberFloor.sizes hp hR, NumberSample.growth hp hf R,
    NumberPop.pop hp hR, product p hR, NumberEnergy.energy hp hR, overlap p hR,
    eventually_ge_atTop 1] with m hn hc hpop hprod he ho hm
  obtain ⟨hw,hb,_,_⟩ := initial hp hm
  obtain ⟨hz,hzx,hzD,hj,hJ⟩ := NumberBase.compare hp hm
  obtain ⟨hh,hx,_,_,hspace,_⟩ := gap p hm
  have hd : 0 < width d := by unfold width; omega
  obtain ⟨hlo,hhi,hD,hpay,hfe⟩ := hc
  obtain ⟨ha,hau,hs,ht⟩ := compares hw hd hr hlo hhi hD
  have hk : 0 < size s F m := lt_of_lt_of_le (by positivity) hlo
  have ha' : (0:ℝ) < (↑(amp (width d)*size s F m:ℕ):ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hg : 0 < payment s d R m := by unfold payment factor; positivity
  obtain ⟨hsm,hfl⟩ := small p hr hm ha' (by exact_mod_cast hau) hpay hg
  have ht' : 0 < T s m := by unfold T; positivity
  have hM' := hM.1
  intro b l q
  refine ⟨{
    N := N s R m
    D := width d
    a := (↑(amp (width d)*size s F m:ℕ):ℝ)
    h := 2*bits s m
    target := (↑(W s m^r:ℕ):ℝ)
    K := amount d*size s F m
    degree := degree (width d) (size s F m) (W s m^r)
    s := b
    m := l
    qmax := q
    C := NumberEnergy.C s d R
    V := 2^(M*(size s F m)^2)
    G := payment s d R m
    t := W s m^r
    J := s
    j := bits s m
    L := T s m
    Q := W s m
    Y := W s m
    hN := hn.1
    hA := by unfold B; positivity
    hB := one_lt_pow₀ hw (by decide)
    hH := hh
    hW := by omega
    ha := ha'
    hh := (price hp hm).1
    hG := hg
    hT := by positivity
    hX := hx.trans (Nat.le_succ _)
    hzX := (Nat.le_mul_of_pos_left _ (by omega)).trans (hzx.trans (Nat.le_succ _))
    hD := lt_trans (by omega) hzD
    hJ := hJ
    hj := hj
    hL := ht'
    hLT := le_rfl
    hQ := by omega
    hZ := hz
    hY := by exact_mod_cast hw
    space := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hspace.trans (Nat.le_succ _))
    pop := hpop
    small := hsm
    floor := hfl
    product := hprod
    hC := NumberEnergy.positive _ _ _
    ht := by positivity
    fixed := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (Nat.cast_nonneg _))
      (by positivity)).trans hprod
    energy := he
    overlap := ho
    large_fee := hfe.trans (Nat.cast_le.mpr ha)
    degree_bound := (bounds hd hk ht).1
    pos := one_lt_pow₀ (by decide) (by positivity)
    pair := pair hM.2 _
    count := by
      unfold amount
      push_cast
      linarith
    risk := risk hd hk ht hs (hpay.trans (Nat.cast_le.mpr ha))
  },by constructor <;> rfl⟩

end BPSW.NumberScalars

#check @BPSW.NumberScalars.exists_constant
#check @BPSW.NumberScalars.build
#print axioms BPSW.NumberScalars.exists_constant
#print axioms BPSW.NumberScalars.build
