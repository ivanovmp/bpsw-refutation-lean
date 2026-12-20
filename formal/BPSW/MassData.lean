import BPSW.MassGrid
import BPSW.MassFee

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassBox BPSW.MassRough

namespace BPSW.MassData


def K (s : ℕ) := 24*s*s
def step (r p : ℕ) := 4*p*(2*r+5)
def N (s m : ℕ) := 2^(bits s m-1)
def lo (p u : ℕ) := 2^(p*u)
def hi (p u : ℕ) := lo p u * 2^u
noncomputable def capValue (s : ℕ) := (↑(4*s:ℕ):ℝ)^(2*s)

variable {s m u p r : ℕ}

structure Facts (s m u p r : ℕ) : Prop where
  pos : 0 < N s m
  equal : X s m = 2*N s m
  zmin : 120120 ≤ hi p u
  tmin : 1 < lo p u
  order : lo p u ≤ hi p u
  zmax : hi p u ≤ N s m
  fits : hi p u ≤ 2^left s m
  exp : 2^u ≤ hi p u
  size : D s m * (hi p u)^(2*r+5) * 2^u ≤ N s m
  slots : m ≤ left s m
  width : 3*m + left s m ≤ right s m
  count : bits s m < left s m * (4*s+1)

theorem bounds (hs : 100 ≤ s) (hp : 1 ≤ p) (hu : 17 ≤ u) (hm : step r p*u ≤ m) :
    Facts s m u p r := by
  obtain ⟨hl,hw,hc,hd,hz,hb⟩ :=
    MassGrid.widths hs hp (by omega : 1 ≤ 2*r+5) (by omega : 1 ≤ u) hm
  have he : hi p u = 2^(p*u+u) := by rw [hi,lo,pow_add]
  have hx : p*u+u ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*r+5)).trans hz
  have hu' : 2^u ≤ hi p u := he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ p*u+u)
  have ht : 1 < lo p u := one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (Nat.mul_pos hp (by omega : 0 < u)).ne'
  refine ⟨by unfold N; positivity,?_,?_,ht,Nat.le_mul_of_pos_right _ (by positivity),
    ?_,?_,hu',?_,hl,hw,hc⟩
  · rw [X,N,mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  · exact le_trans (by decide : 120120 ≤ 2^17)
      ((Nat.pow_le_pow_right (by decide) hu).trans hu')
  · rw [he,N]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [he]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [D,N,he,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cap (h : Facts s m u p r) (hm : 1 ≤ m)
    (i : ℕ) (hi' : i ∈ rough (N s m) (hi p u)) : F s m i ≤ capValue s := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi').1
  rw [← h.equal] at hu
  have hn := h.pos
  have he : 1 < 2^left s m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.ne_of_gt (hm.trans h.slots))
  have hx : X s m < (2^left s m)^(4*s+1) := by
    rw [X,← pow_mul]; exact Nat.pow_lt_pow_right (by decide) h.count
  rw [F]
  split
  · exact BoxWeight.cap (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun _ hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) he hx
      (by omega) (by omega) _
  · unfold capValue; positivity

end BPSW.MassData

#check @BPSW.MassData.bounds
#check @BPSW.MassData.cap
#print axioms BPSW.MassData.bounds
#print axioms BPSW.MassData.cap
