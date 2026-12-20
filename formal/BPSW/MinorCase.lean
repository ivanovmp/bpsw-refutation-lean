import BPSW.MinorAllowance
import BPSW.MinorApprox
import BPSW.MinorBudget

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 400000
open scoped BigOperators Classical


namespace BPSW.MinorCase


open Filter BPSW.TagChoice BPSW.MinorCell BPSW.MinorPower BPSW.MinorTarget
open BPSW.MinorTemplate BPSW.BandFamily BPSW.PairTags

structure Data where
  b : ℕ
  I : Finset ℕ
  P : ℕ → Finset ℕ
  y : ℕ
  i : ℕ
  k : ℕ
  L : ℕ
  V : ℕ
  N : ℕ
  v : ℕ
  S : Finset ℕ
  T : Finset ℕ
  D : ℕ → ℝ
  B : ℕ → ℝ
  r : ℕ → Tags I P
  hf : Family 8000 b I P
  hg : 244 ≤ BandGrid.g 8000 b
  hy : (tags I P y).Nonempty
  hb : 2^28 ≤ b
  hY : b^4500 ≤ 2^y
  prime : ∀ j ∈ I, ∀ p ∈ P j, p.Prime ∧ b^900 < p
  trial : ∀ j : ↥I, ∀ p ∈ P j, (b^8000*(MinorTrial.lowerSet I P j).card)^20 ≤ p
  box : Box b N k v y L V S T D B
  short : 2*M b*MinorBand.R 8000 b I ≤ n b
  rough : 2*(M b+1)*MinorBand.R 8000 b I ≤ v
  sep : 512*(n b)^2 ≤ k
  sec : ∀ a ∈ tags I P y, product (r a) = a
  dyad : i ≤ width b * MinorBand.R 8000 b I

def l (d : Data) := MinorMoment.q d.b - 1
def U (d : Data) := 2^d.i*2^d.y*d.L
def Z (d : Data) := MinorForward.span (l d) d.i (2^d.y)
abbrev Sample (d : Data) := Template d.I d.P (width d.b) (l d)
noncomputable def samples (d : Data) : Finset (Sample d) :=
  family d.r (width d.b) (l d) d.y d.i

noncomputable def cost (d : Data) : ℝ :=
  (2:ℝ)^(80*(n d.b)^2) * (512 * 2^((n d.b)^2) / 2^(d.k/2)) +
    2^(5*n d.b+21) / 2^(80*(n d.b)^2)

def Close (d : Data) (κ : ℝ) (p : Sample d → ℝ) :=
  ∀ z ∈ samples d, |(tally 8000 d.b d.y d.i d.L d.V d.r z:ℝ) -
    ((U d:ℝ)*d.V)*κ*p z| ≤ ((U d:ℝ)*d.V)*cost d

def Small (d : Data) (p : Sample d → ℝ) :=
  ‖∑ z ∈ samples d, (p z:ℂ)*amp d.b d.y d.i z‖*(d.b:ℝ)^(26*n d.b) ≤ 15

def Supply := ∀ d : Data, ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
  ∃ p : Sample d → ℝ, Close d κ p ∧ Small d p

theorem len (d : Data) : l d+1 = MinorMoment.q d.b ∧ n d.b = 2*(l d+1) := by
  have hh : l d + 1 = MinorMoment.q d.b := Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr (by unfold MinorMoment.q; positivity))
  exact ⟨hh,by rw [hh,n,j,pow_succ']; rfl⟩

theorem size (d : Data) : width d.b + 1 = M d.b := by
  have hb := d.hb
  have hh := (sizes (by omega : 2^14 ≤ d.b)).1
  unfold width
  omega

private theorem apply_case (d : Data) (h : Supply) :
    MinorTransfer.ret (MinorFixed.tests 8000 d.b d.y) d.r d.b d.y d.i d.L d.V
      (MinorMoment.q d.b)*(d.b:ℝ)^(26*n d.b) ≤ 16*↑(2^d.i*2^d.y*d.L:ℕ)*d.V := by
  obtain ⟨κ,hk,hk',p,hp,hi⟩ := h d
  obtain ⟨hn,hs⟩ := MinorBudget.base d.hb
  have hb : 1 ≤ d.b := le_trans (by decide) d.hb
  have hc : cost d * 2^(6*(n d.b)^2) * (d.b:ℝ)^(26*n d.b) ≤ 1 :=
    MinorBudget.price hb hn hs d.sep
  obtain ⟨_,_,hl,hV⟩ := MinorCount.limits d.box
  have hL : 0 < d.L := lt_of_lt_of_le (by positivity) hl
  have ht := MinorTemplate.moment_eq d.hf hL hV d.sec d.i (l d)
  rw [(len d).1] at ht
  have ha := MinorAllowance.total_le d.hf d.hg d.hy d.r hn (len d).2
    (by rw [size]; exact d.short) d.dyad
  rw [mul_assoc (16:ℝ)]
  exact MinorApprox.transfer (samples d) (amp d.b d.y d.i) (tally 8000 d.b d.y d.i d.L d.V d.r)
    p (by positivity : 0 ≤ (U d:ℝ)*d.V) hk hk' (by positivity : 0 ≤ (d.b:ℝ)^(26*n d.b))
    (by unfold cost; positivity : 0 ≤ cost d) ht ha hc hp hi

theorem bound (h : Supply) : MinorMoment.Bound 8000 := by
  filter_upwards [BandGrid.grows 8000 244,MinorBand.prime_lower 8000 900,
    MinorBand.tags_lower 8000 4500 (by decide),MinorTrial.bound 8000,
    eventually_ge_atTop (2^28:ℕ)] with b hg hp ht hc hb
  intro I P hf y hy N k v L V S T D B hx h1 h2 h3 r hr i hi
  exact apply_case ⟨b,I,P,y,i,k,L,V,N,v,S,T,D,B,r,hf,hg,hy,hb,ht I P hf y hy,
    hp I P hf,hc I P hf,hx,h1,h2,h3,hr,hi⟩ h

theorem not_correct_ss (h : Supply) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorMoment.not_correct_ss (bound h)

end BPSW.MinorCase

#check @BPSW.MinorCase.len
#check @BPSW.MinorCase.size
#check @BPSW.MinorCase.bound
#check @BPSW.MinorCase.not_correct_ss
#print axioms BPSW.MinorCase.len
#print axioms BPSW.MinorCase.size
#print axioms BPSW.MinorCase.bound
#print axioms BPSW.MinorCase.not_correct_ss
