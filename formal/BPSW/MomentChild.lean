import BPSW.MomentMass
import BPSW.MarkShift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentChild


open BPSW.MomentGrid BPSW.MomentMass BPSW.MarkNewton BPSW.MarkShift
variable {k s b Z P W : ℕ} {a l : ℤ}

def zoom (hz : Z = P*W) (c : Fin P) (n : Fin W) : Fin Z :=
  ⟨c.val+P*n.val, by
    have h := Nat.mul_le_mul_left P n.isLt
    rw [Nat.mul_succ] at h
    omega⟩

private theorem join (hz : Z = P*W) (c : Fin P) (x : Rows k Z) (u : Rows s W) :
    row k a l (Fin.append x (fun i => zoom hz c (u i))) =
      row k a l x + row k (a+l*c.val) (l*P) u := by
  unfold row
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold zoom
  push_cast
  ring_nf

theorem include_child (hz : Z = P*W) (c : Fin P) (x y : Rows k Z) {η : Vec k}
    (hη : η ∈ diffs k s W (a+l*c.val) (l*P)) :
    row k a l x - row k a l y + η ∈ diffs k (k+s) Z a l := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hη
  refine Finset.mem_image.mpr ⟨(Fin.append x (fun i => zoom hz c (u i)),
    Fin.append y (fun i => zoom hz c (v i))),Finset.mem_univ _,?_⟩
  simp only [join]
  abel

def castRow (x : Rows b Z) := fun i => ((x i).val:ℤ)

def moved (c : ℤ) (x : Rows b Z) := fun i => castRow x i - c

theorem power_eq (x : Rows b Z) (i : Fin k) :
    row k a l x i = power (affine a l (castRow x)) (i.val+1) := by
  simp only [row,Finset.sum_apply,p,power,affine,castRow]

theorem relation (hl : l ≠ 0) (c : Fin P) {y y' : Rows k Z} {η η' : Vec k}
    (hu : η ∈ diffs k s W (a+l*c.val) (l*P))
    (hu' : η' ∈ diffs k s W (a+l*c.val) (l*P))
    (he : η - row k a l y = η' - row k a l y') (d : ℕ) (hd : d ≤ k) :
    power (moved c.val y) d ≡ power (moved c.val y') d [ZMOD (P:ℤ)^d] := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨u',v'⟩,_,rfl⟩ := Finset.mem_image.mp hu'
  refine match_power (a:=a) hl (castRow y) (castRow y') (castRow u) (castRow v)
    (castRow u') (castRow v') ?_ d hd
  intro j hj hjk
  let i : Fin k := ⟨j-1,by omega⟩
  have ht := congrFun he i
  simp only [Pi.sub_apply,power_eq,show i.val+1 = j from Nat.sub_add_cancel hj] at ht
  exact ht

end BPSW.MomentChild

#check @BPSW.MomentChild.include_child
#check @BPSW.MomentChild.power_eq
#check @BPSW.MomentChild.relation
#print axioms BPSW.MomentChild.include_child
#print axioms BPSW.MomentChild.power_eq
#print axioms BPSW.MomentChild.relation
