import BPSW.MinorMarkedGrid
import BPSW.MinorAngleTest
import BPSW.GramMinorArc

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.GramShortVector

open MinorCase (Data)
open MinorMidpoint (Point Site grid res space)
open MinorMarkedGrid (s k)
open MinorLine (Vec dot det)
open MinorFrame (primitive)
open MinorTarget (width)
open MinorArray (Pick total)
open MinorMenu (drop)

def L (d : Data) : ℕ := 2^((d.y+4)/5)
def D (d : Data) : ℕ := 2^((7*d.y+9)/10)

variable {d : Data} {t : Point} {x : Site d}

/-- The first part of the menu excludes every shorter linear return
at the scale set by its denominator. -/
theorem lower_return (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (w : Vec) (hw : det x.2 w = 1)
    {j : ℕ} (hj : 0 < j) (hL : j ≤ L d) (a : ℤ) :
    let S := dot (s d) (k t) x.2
    let T := (total (drop x.1 q):ℤ)*dot (s d) (k t) w
    S < (D d:ℤ)*|(j:ℤ)*T-a*S| := by
  dsimp only
  have hq : (q,j) ∈ (MinorMenu.data 8000 d.b d.y x.1).picks :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hj,hL⟩⟩
  have hlegal := (MinorAngleTest.legal d x).fst (q,j) hq
  change 0 < j*total (drop x.1 q) ∧ j*total (drop x.1 q) ≤ 2^MinorPower.n d.b at hlegal
  have hlt : (↑(j*total (drop x.1 q):ℕ):ℤ) < dot (s d) (k t) x.2 :=
    lt_of_le_of_lt (by exact_mod_cast hlegal.2) (MinorMarkedGrid.lower ht hx)
  obtain ⟨u,c,huc⟩ := MinorMarkedGrid.completion d t
  have hpass : MinorAngular.check 8000 d.b d.y (s d) (k t) x.1 x.2 :=
    (Finset.mem_filter.mp hx).2.2
  have hreject : ¬ MinorLine.Bad x.2 (s d) (k t) (j*total (drop x.1 q)) 1 (D d) :=
    hpass.1 (q,j) hq
  by_contra! hgood
  apply hreject
  apply (MinorLine.linear huc hw hlegal.1 hlt 1 (D d)).mpr
  exact ⟨a, by simpa only [Nat.cast_mul, Nat.cast_one, one_mul, mul_assoc] using hgood⟩

theorem exists_short (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (w : Vec) (hw : det x.2 w = 1) :
    let Δ := total (drop x.1 q)
    let S := dot (s d) (k t) x.2
    let T := (Δ:ℤ)*dot (s d) (k t) w
    ∃ v : Vec, primitive v ∧ |v.2| ≤ (L d:ℤ) ∧
      S < (D d:ℤ)*(S*v.1+T*v.2) ∧ (L d:ℤ)*(S*v.1+T*v.2) ≤ S := by
  let S := dot (s d) (k t) x.2
  let T := (total (drop x.1 q):ℤ)*dot (s d) (k t) w
  change ∃ v : Vec, primitive v ∧ |v.2| ≤ (L d:ℤ) ∧
    S < (D d:ℤ)*(S*v.1+T*v.2) ∧ (L d:ℤ)*(S*v.1+T*v.2) ≤ S
  have hS : 0 < S := lt_of_le_of_lt (Nat.cast_nonneg _) (MinorMarkedGrid.lower ht hx)
  have hGS : (S.toNat:ℤ) = S := Int.toNat_of_nonneg hS.le
  have hG : 0 < S.toNat := by exact_mod_cast (show (0:ℤ) < S.toNat by rwa [hGS])
  have hL : 0 < L d := pow_pos (by decide : 0 < (2:ℕ)) _
  obtain ⟨j, hj, hjL, ⟨a, ha⟩, hmin, _⟩ :=
    GramShortReturn.exists_min T hG hL
  have hcop := GramMinorArc.center_coprime hj ha hmin
  let c := (a % (j:ℤ)).toNat
  have hJ : 0 < (j:ℤ) := by exact_mod_cast hj
  have hc : (c:ℤ) = a % (j:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hJ.ne')
  have hcg : Int.gcd (a % (j:ℤ)) (j:ℤ) = 1 := by
    rw [← hc]
    exact hcop
  have hap : a.natAbs.Coprime j := by
    rw [Int.gcd_emod] at hcg
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hcg
  let r := (j:ℤ)*T-a*S
  have hrL : (L d:ℤ)*|r| ≤ S := by
    rwa [hGS] at ha
  have hrD : S < (D d:ℤ)*|r| := lower_return ht hx q w hw hj hjL a
  have hv₂ : |(j:ℤ)| ≤ (L d:ℤ) := by
    rw [abs_of_nonneg hJ.le]
    exact_mod_cast hjL
  by_cases hr : 0 ≤ r
  · refine ⟨(-a,(j:ℤ)), ?_, hv₂, ?_⟩
    · simpa only [primitive, Int.natAbs_neg, Int.natAbs_natCast] using hap
    · have he : S*(-a)+T*(j:ℤ) = r := by unfold r; ring
      rw [abs_of_nonneg hr] at hrL hrD
      exact ⟨by simpa only [he] using hrD, by simpa only [he] using hrL⟩
  · refine ⟨(a,-(j:ℤ)), ?_, by simpa only [abs_neg] using hv₂, ?_⟩
    · simpa only [primitive, Int.natAbs_neg, Int.natAbs_natCast] using hap
    · have he : S*a+T*(-(j:ℤ)) = -r := by unfold r; ring
      rw [abs_of_neg (lt_of_not_ge hr)] at hrL hrD
      exact ⟨by simpa only [he] using hrD, by simpa only [he] using hrL⟩

end BPSW.GramShortVector

#check @BPSW.GramShortVector.L
#print axioms BPSW.GramShortVector.L
#check @BPSW.GramShortVector.D
#print axioms BPSW.GramShortVector.D
#check @BPSW.GramShortVector.lower_return
#print axioms BPSW.GramShortVector.lower_return
#check @BPSW.GramShortVector.exists_short
#print axioms BPSW.GramShortVector.exists_short
