import BPSW.MinorCount
import BPSW.MinorProbe

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorProbeCount


open BPSW.MinorCount BPSW.MinorCell BPSW.MinorProbe
variable {b N k v y L V a c j A Q : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

private theorem values (R : ℕ) :
    ((Finset.Icc (-(R:ℤ)) R).erase 0).card = 2*R := by
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
  omega

theorem card (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (ha0 : 2^y ≤ a) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) (hj : 0 < j) (hj' : j ≤ 2^v)
    (hQ : 0 < Q) (Δ : ℕ) :
    ((layer a c S T D B z).filter
      (fun p => Bad j A Q (Δ*c*p.1.1) p.2.2)).card * (2^y*Q) ≤ 8*L*V*A := by
  let Y := (2:ℕ)^y
  let E := (layer a c S T D B z).filter (fun p => Bad j A Q (Δ*c*p.1.1) p.2.2)
  let M := L/(Y*V)+1
  let R := 2*V*A/Q
  let H := (Finset.Icc (-(R:ℤ)) R).erase 0
  let U := Finset.Ioc V (2*V)
  obtain ⟨_,_,hL,hv⟩ := limits h
  have data (p : Pair) (hp : p ∈ E) :
      p.1.1 ∈ Finset.Ioc L (2*L) ∧ p.1.2 ∈ U ∧ p.2.2 ∈ U ∧
      (a*p.2.2).Coprime (c*p.1.2) ∧ p.2.2.Coprime j ∧
      ∃ w ∈ H, (Δ:ℤ)*z*w ≡ (↑(j*p.1.2:ℕ):ℤ) [ZMOD (p.2.2:ℤ)] := by
    obtain ⟨hl,w,hw,hq,hw'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0,hw0,he⟩ := Finset.mem_filter.mp hl
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp h0
    have hu := (Finset.mem_product.mp h1).1
    have hn := (Finset.mem_product.mp h1).2
    have hs := (Finset.mem_product.mp h2).2
    have hR : w.natAbs ≤ R := by
      rw [show R = 2*V*A/Q from rfl,Nat.le_div_iff_mul_le hQ,mul_comm _ Q]
      exact hq.trans ((Nat.mul_le_mul_left A (Finset.mem_Ioc.mp (h.right hs)).2).trans_eq
        (mul_comm _ _))
    have hwH : w ∈ H := by
      refine Finset.mem_erase.mpr ⟨hw,Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
      simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hR
    simp only [wt,mul_ne_zero_iff] at hw0
    exact ⟨h.left hu,h.right hn,h.right hs,(reversible h ha ha' hc hc' hac hz hl).2,
      MinorDet.small (h.roughR _ hs hw0.2.2) hj hj',w,hwH,transfer he hw'⟩
  choose! w hw using fun p hp => (data p hp).2.2.2.2.2
  let f (p : Pair) := (p.2.2,w p,(p.1.1-(L+1))/(a*p.2.2))
  have hcap : E.card ≤ V * (2*R*M) := by
    have ht : U.card = V := by unfold U; rw [Nat.card_Ioc]; omega
    rw [← ht,← values R,← Finset.card_range M,← Finset.card_product,← Finset.card_product]
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hu,_,hs,_⟩ := data p hp
      refine Finset.mem_product.mpr ⟨hs,Finset.mem_product.mpr
        ⟨(hw p hp).1,Finset.mem_range.mpr ?_⟩⟩
      have he := (Finset.mem_Ioc.mp hu).2
      have hf : Y*V ≤ a*p.2.2 := Nat.mul_le_mul ha0 (Finset.mem_Ioc.mp hs).1.le
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right (by omega : p.1.1-(L+1) ≤ L)).trans
        (Nat.div_le_div_left hf (by unfold Y; positivity)))
    rintro ⟨⟨u,n⟩,r,s⟩ hp ⟨⟨u',n'⟩,r',s'⟩ hq hf
    simp only [f,Prod.mk.injEq] at hf
    obtain ⟨rfl,he,hd⟩ := hf
    obtain ⟨hu,hn,hs,hco,hj0,_⟩ := data _ hp
    obtain ⟨hu',hn',_⟩ := data _ hq
    have hs0 : V < s := (Finset.mem_Ioc.mp hs).1
    have h1 := (hw _ hp).2
    rw [he] at h1
    have hnn : n = n' := MinorProbe.unique hj0 hs0
      (Finset.mem_Ioc.mp hn) (Finset.mem_Ioc.mp hn') (h1.symm.trans (hw _ hq).2)
    subst n'
    have hdet := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
    have hdet' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
    obtain ⟨rfl,rfl⟩ := MinorDet.recover (by omega : 0 < a) (hv.trans hs0)
      (Finset.mem_Ioc.mp hu).1 (Finset.mem_Ioc.mp hu').1 hco
      (r:=r) (r':=r') (hdet.trans hdet'.symm) hd
    rfl
  have hm : M*(Y*V) ≤ 2*L := by
    unfold M
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self L (Y*V)
    change Y*V ≤ L at hL
    omega
  calc
    _ ≤ V*(2*R*M)*(Y*Q) := Nat.mul_le_mul_right _ hcap
    _ = 2*(R*Q)*(M*(Y*V)) := by ring
    _ ≤ 2*(2*V*A)*(2*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.div_mul_le_self _ _)) hm
    _ = _ := by ring

end BPSW.MinorProbeCount

#check @BPSW.MinorProbeCount.card
#print axioms BPSW.MinorProbeCount.card
