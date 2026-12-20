import BPSW.MinorDet

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorCount


open BPSW.MinorCell BPSW.ArcGate BPSW.MinorDet

abbrev Point := ℕ × ℕ
abbrev Pair := Point × Point

def det (a b : ℕ) (p : Pair) : ℤ := t a b (p.1.1*p.1.2) (p.2.1*p.2.2)

noncomputable def wt (D B : ℕ → ℝ) (p : Pair) :=
  (D p.1.1 * B p.1.2)*(D p.2.1 * B p.2.2)

noncomputable def layer (a b : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) (z : ℤ) :=
  ((S ×ˢ T) ×ˢ (S ×ˢ T)).filter fun p => wt D B p ≠ 0 ∧ det a b p = z

variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

theorem limits (h : Box b N k v y L V S T D B) :
    8*2^y ≤ (2:ℕ)^v ∧ 2^v ≤ V ∧ 2^y*V ≤ L ∧ 0 < V := by
  have he : 8*2^y ≤ (2:ℕ)^v := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h.yhigh)
    rw [pow_add,mul_comm]
    exact le_rfl
  have hh : 2^y ≤ (2:ℕ)^(2*k) :=
    Nat.pow_le_pow_right (by decide) (by have := h.yhigh; have := h.vk; omega)
  exact ⟨he,(Nat.pow_le_pow_right (by decide) h.vk).trans h.short,
    (Nat.mul_le_mul_right V hh).trans h.long,(by positivity : 0 < (2:ℕ)^k).trans_le h.short⟩

theorem reversible (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) {p : Pair}
    (hp : p ∈ layer a c S T D B z) :
    z ≠ 0 ∧ (a*p.2.2).Coprime (c*p.1.2) := by
  obtain ⟨hp0,hw,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp0
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp hp1
  obtain ⟨_,hs⟩ := Finset.mem_product.mp hp2
  simp only [wt,mul_ne_zero_iff] at hw
  have hu' := h.roughL _ hu hw.1.1
  have hn' := h.roughR _ hn hw.1.2
  have hs' := h.roughR _ hs hw.2.2
  have hh := (limits h).1
  have h0 := nonzero ha (by omega : a ≤ 2^v) hac hu' hn' p.2.1 p.2.2
  have ht : |t a c (p.1.1*p.1.2) (p.2.1*p.2.2)| ≤ (↑(2^v:ℕ):ℤ) := by
    unfold det at he
    rw [he]
    exact hz.trans (Int.ofNat_le.mpr (by omega))
  refine ⟨he ▸ (show det a c p ≠ 0 from h0),?_⟩
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨⟨hac,(small hn' (by omega : 0 < a) (by omega)).symm⟩,
    small hs' hc (by omega),(coprime hn' h0 ht).symm⟩

theorem count (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (ha0 : 2^y ≤ a) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) :
    (layer a c S T D B z).card * 2^y ≤ 2*(L*V) := by
  let Y := (2:ℕ)^y
  let E := layer a c S T D B z
  let M := L/(Y*V)+1
  let f := fun p : Pair => (p.1.2,p.2.2,(p.1.1-(L+1))/(a*p.2.2))
  have ranges {p : Pair} (hp : p ∈ E) :
      p.1.1 ∈ Finset.Ioc L (2*L) ∧ p.1.2 ∈ Finset.Ioc V (2*V) ∧
      p.2.2 ∈ Finset.Ioc V (2*V) ∧ det a c p = z := by
    obtain ⟨hp0,_,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp0
    exact ⟨h.left (Finset.mem_product.mp hp1).1,h.right (Finset.mem_product.mp hp1).2,
      h.right (Finset.mem_product.mp hp2).2,he⟩
  obtain ⟨_,_,hL,hv⟩ := limits h
  have hY : 0 < Y := by unfold Y; positivity
  have hcap : E.card ≤ V * (V*M) := by
    let T' := Finset.Ioc V (2*V)
    have ht : T'.card = V := by unfold T'; rw [Nat.card_Ioc]; omega
    rw [← ht,← Finset.card_range M,← Finset.card_product,← Finset.card_product]
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨h0,h1,h2,_⟩ := ranges hp
      refine Finset.mem_product.mpr ⟨h1,Finset.mem_product.mpr ⟨h2,Finset.mem_range.mpr ?_⟩⟩
      have he := (Finset.mem_Ioc.mp h0).2
      have hf : Y*V ≤ a*p.2.2 := Nat.mul_le_mul ha0 (Finset.mem_Ioc.mp h2).1.le
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right (by omega : p.1.1-(L+1) ≤ L)).trans
        (Nat.div_le_div_left hf (by positivity)))
    rintro ⟨⟨u,n⟩,r,s⟩ hp ⟨⟨u',n'⟩,r',s'⟩ hq hf
    simp only [f,Prod.mk.injEq] at hf
    obtain ⟨rfl,rfl,hd⟩ := hf
    obtain ⟨h0,_,h2,he⟩ := ranges hp
    obtain ⟨h0',_,_,he'⟩ := ranges hq
    have hs : V < s := (Finset.mem_Ioc.mp h2).1
    obtain ⟨rfl,rfl⟩ := recover (by omega : 0 < a) (hv.trans hs)
      (Finset.mem_Ioc.mp h0).1 (Finset.mem_Ioc.mp h0').1
      (reversible h ha ha' hc hc' hac hz hp).2 (r:=r) (r':=r') (he.trans he'.symm) hd
    rfl
  have hm : M*(Y*V) ≤ 2*L := by
    unfold M
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self L (Y*V)
    change Y*V ≤ L at hL
    omega
  calc
    _ ≤ V*(V*M)*Y := Nat.mul_le_mul_right _ hcap
    _ = V*(M*(Y*V)) := by ring
    _ ≤ V*(2*L) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end BPSW.MinorCount

#check @BPSW.MinorCount.limits
#check @BPSW.MinorCount.reversible
#check @BPSW.MinorCount.count
#print axioms BPSW.MinorCount.limits
#print axioms BPSW.MinorCount.reversible
#print axioms BPSW.MinorCount.count
