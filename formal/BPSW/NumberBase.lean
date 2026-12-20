import BPSW.BoxClosure

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic

namespace BPSW.NumberBase

def step (s m : ℕ) := 3*s*m
def W (s m : ℕ) := 2^step s m
def cap (s r m : ℕ) := W s m ^ (8*s-(r+4))
def width (d : ℕ) := 2*d+2
def N (s R m : ℕ) := X s m / (R*bits s m)
noncomputable def P (s : ℕ) := 60000 * (s:ℝ)
noncomputable def G (d : ℕ) := 1 + 20000 * (d:ℝ)

structure Good (s d r : ℕ) extends Parameters s d where
  hr : 10 ≤ r
  margin : 2*d*(r+10) ≤ s

variable {s d r m : ℕ}

theorem powers (s m : ℕ) :
    bits s m = 8*s*step s m ∧ X s m = W s m^(8*s) ∧ T s m = W s m^8 := by
  refine ⟨by unfold bits step; ring,?_,?_⟩
  · rw [X,W,← pow_mul]
    congr 1
    unfold bits step
    ring
  rw [T,W,← pow_mul]
  congr 1
  unfold smooth step
  ring

theorem initial (p : Parameters s d) (hm : 0 < m) :
    1 < W s m ∧ 100 ≤ bits s m ∧ m ≤ step s m ∧ W s m ≤ X s m := by
  have hs := (widths p hm).1
  have hm' : m ≤ step s m := Nat.le_mul_of_pos_left _ (by omega : 0 < 3*s)
  refine ⟨one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show step s m ≠ 0 by omega),
    hs.trans (widths p hm).2.2.1,hm',?_⟩
  rw [(powers s m).2.1]
  exact Nat.le_self_pow (by omega) _

theorem compare (p : Parameters s d) (hm : 0 < m) :
    W s m^2 ≤ Z s d m ∧ W s m*Z s d m ≤ X s m ∧
    X s m+1 < Z s d m ^ (width d + 1) ∧ X s m + 1 ≤ Z s d m * 2^bits s m ∧
    X s m+1 ≤ T s m ^ (2^s) := by
  obtain ⟨hw,hl,_,_⟩ := initial p hm
  obtain ⟨_,_,hZ,_⟩ := lengths p m
  have hd := p.big
  have hsd := p.wide
  have hs : 1 < s := by omega
  have ht := (powers s m).1
  have h1 : step s m*2 ≤ bits s m/d := by
    rw [Nat.le_div_iff_mul_le (by omega),ht]
    nlinarith [Nat.mul_le_mul_right (step s m) hsd]
  have h2 : step s m + bits s m/d ≤ bits s m := by
    have : bits s m/d ≤ bits s m/2 := Nat.div_le_div_left (by omega) (by decide)
    omega
  have hz : W s m^2 ≤ Z s d m := by
    rw [W,← pow_mul]; exact Nat.pow_le_pow_right (by decide) h1
  have hz' : 2 ≤ Z s d m := by
    have := (Nat.pow_lt_pow_right hw (by decide : 1 < 2))
    rw [pow_one] at this
    omega
  have hx : X s m+1 ≤ 2^(bits s m+1) := by
    rw [X,pow_succ]
    have := Nat.one_le_pow (bits s m) 2 (by decide)
    omega
  refine ⟨hz,?_,?_,?_,?_⟩
  · rw [W,Z,← pow_add]; exact Nat.pow_le_pow_right (by decide) h2
  · refine hx.trans_lt ?_
    rw [Z,← pow_mul,width]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  · refine hx.trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hz'
  refine hx.trans ?_
  rw [T,← pow_mul]
  have hh := (widths p hm).2.1
  have hp := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := s)) (by omega :
    0 < smooth s m)
  rw [(lengths p m).1] at hp
  exact Nat.pow_le_pow_right (by decide) hp

theorem gap (p : Good s d r) (hm : 0 < m) :
    0 < cap s r m ∧ cap s r m ≤ X s m ∧ cap s r m < (W s m^2)^(8*s) ∧
    W s m^r * (W s m * W s m^2 * cap s r m) * W s m = X s m ∧
    W s m * (T s m * cap s r m) ≤ X s m ∧
    X s m + 1 ≤ cap s r m * T s m^(r+4) := by
  have hw := (initial p.toParameters hm).1
  have hp : 0 < W s m := by omega
  have hh : r+4 ≤ 8*s := by
    have := Nat.le_mul_of_pos_left (r+10) (by have := p.big; omega : 0 < 2*d)
    have := p.margin
    omega
  have hr := p.hr
  obtain ⟨_,hx,ht⟩ := powers s m
  rw [hx,ht,cap,← pow_mul,← pow_mul]
  refine ⟨by positivity,Nat.pow_le_pow_right hp (by omega),
    Nat.pow_lt_pow_right hw (by omega),?_,?_,?_⟩
  · rw [← pow_succ',← pow_add,← pow_add,← pow_succ]
    congr 1; omega
  · rw [← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right hp (by omega)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right hw (by omega)

end BPSW.NumberBase

#check @BPSW.NumberBase.powers
#check @BPSW.NumberBase.initial
#check @BPSW.NumberBase.compare
#check @BPSW.NumberBase.gap
#print axioms BPSW.NumberBase.powers
#print axioms BPSW.NumberBase.initial
#print axioms BPSW.NumberBase.compare
#print axioms BPSW.NumberBase.gap
