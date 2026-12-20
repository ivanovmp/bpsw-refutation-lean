import BPSW.MinorFrame
import BPSW.MinorVertex
import BPSW.MinorPieces
import Mathlib.Data.Int.Interval

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped Classical
open BPSW.BandFamily BPSW.MinorArray BPSW.MinorRoot BPSW.MinorFrame BPSW.MinorVertex

namespace BPSW.MinorPlace

abbrev Place (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  Arr I P m × MinorLine.Vec

noncomputable def clip (Z : ℕ) : Finset MinorLine.Vec :=
  Finset.Icc (-(Z:ℤ)) (Z:ℤ) ×ˢ Finset.Icc (-(Z:ℤ)) (Z:ℤ)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

def encode (g : Root) (x : Vertex I P m) : Place I P m :=
  (x.1, back g ((pos x).1,(pos x).2))

def decode (g : Root) (a : Place I P m) : Vertex I P m :=
  (a.1, (act g a.2).1.toNat / total a.1, (act g a.2).2.toNat)

noncomputable def places (I : Finset ℕ) (P : ℕ → Finset ℕ) (m U L V Z : ℕ) (g : Root) :
    Finset (Place I P m) :=
  (Finset.univ ×ˢ clip Z).filter fun a =>
    MinorArray.Unique a.1 ∧ primitive a.2 ∧
      (U:ℤ) ≤ (act g a.2).1 ∧ (act g a.2).1 ≤ ↑(16*U:ℕ) ∧
      (V:ℤ) < (act g a.2).2 ∧ (act g a.2).2 ≤ ↑(2*V:ℕ) ∧
      ↑(total a.1 * L:ℕ) < (act g a.2).1 ∧ (act g a.2).1 ≤ ↑(total a.1 * (2*L):ℕ) ∧
      (total a.1:ℤ) ∣ (act g a.2).1

variable {J b U L V Z : ℕ} {g : Root}

theorem decode_encode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (x : Vertex I P m) : decode g (encode g x) = x := by
  simp only [decode, encode, act_back hU hV hg, pos, Int.toNat_natCast,
    Nat.mul_div_cancel_left x.2.1 (MinorPieces.size hf x.1).1]

theorem encode_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {x : Vertex I P m} (hx : x ∈ vertices I P m U L V)
    (hclip : (encode g x).2 ∈ clip Z) : encode g x ∈ places I P m U L V Z g := by
  obtain ⟨hb, hu, hc, hlow, hhigh⟩ := Finset.mem_filter.mp hx
  obtain ⟨huL, hsV⟩ := Finset.mem_product.mp (Finset.mem_product.mp hb).2
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp huL
  obtain ⟨hslo, hshi⟩ := Finset.mem_Ioc.mp hsV
  have he : act g (encode g x).2 = (((pos x).1 : ℤ), ((pos x).2 : ℤ)) := act_back hU hV hg _
  have hprim : primitive (encode g x).2 := by
    apply (primitive_act hU hV hg _).mp
    rw [he]
    simpa only [primitive, Int.natAbs_natCast] using hc
  have hl : total x.1*L < (pos x).1 :=
    Nat.mul_lt_mul_of_pos_left hlo (MinorPieces.size hf x.1).1
  have hh : (pos x).1 ≤ total x.1*(2*L) := Nat.mul_le_mul_left _ hhi
  have hd : total x.1 ∣ (pos x).1 := dvd_mul_right _ _
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hclip⟩, ?_⟩
  rw [he]
  exact ⟨hu, hprim, Int.ofNat_le.mpr hlow, Int.ofNat_le.mpr hhigh,
    Int.ofNat_lt.mpr hslo, Int.ofNat_le.mpr hshi, Int.ofNat_lt.mpr hl,
    Int.ofNat_le.mpr hh, Int.natCast_dvd_natCast.mpr hd⟩

private theorem decode_pos {a : Place I P m} (ha : a ∈ places I P m U L V Z g) :
    (((pos (decode g a)).1 : ℤ), ((pos (decode g a)).2 : ℤ)) = act g a.2 := by
  obtain ⟨_, _, _, hu, _, hv, _, _, _, hdvd⟩ := Finset.mem_filter.mp ha
  let z := act g a.2
  have h₁ : (z.1.toNat : ℤ) = z.1 := Int.toNat_of_nonneg ((Int.natCast_nonneg U).trans hu)
  have h₂ : (z.2.toNat : ℤ) = z.2 := Int.toNat_of_nonneg ((Int.natCast_nonneg V).trans hv.le)
  have hd : total a.1 ∣ z.1.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [h₁]
    exact hdvd
  apply Prod.ext
  · change ((total a.1*(z.1.toNat/total a.1):ℕ):ℤ) = z.1
    rw [Nat.mul_div_cancel' hd, h₁]
  · exact h₂

theorem decode_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {a : Place I P m} (ha : a ∈ places I P m U L V Z g) :
    decode g a ∈ vertices I P m U L V := by
  obtain ⟨_, hu, hp, hlow, hhigh, hslo, hshi, hlonglo, hlonghi, _⟩ := Finset.mem_filter.mp ha
  let x := decode g a
  have he := decode_pos ha
  have he₁ : ((pos x).1 : ℤ) = (act g a.2).1 := congrArg Prod.fst he
  have he₂ : ((pos x).2 : ℤ) = (act g a.2).2 := congrArg Prod.snd he
  have hp' : primitive (((pos x).1 : ℤ), ((pos x).2 : ℤ)) := by
    rw [he]
    exact (primitive_act hU hV hg _).mpr hp
  have hc : (pos x).1.Coprime (pos x).2 := by
    simpa only [primitive, Int.natAbs_natCast] using hp'
  have hu₁ : U ≤ (pos x).1 := by
    exact_mod_cast (show (U:ℤ) ≤ ((pos x).1:ℤ) by rwa [he₁])
  have hu₂ : (pos x).1 ≤ 16*U := by
    exact_mod_cast (show ((pos x).1:ℤ) ≤ ↑(16*U:ℕ) by rwa [he₁])
  have hs₁ : V < x.2.2 := by
    exact_mod_cast (show (V:ℤ) < ((pos x).2:ℤ) by rwa [he₂])
  have hs₂ : x.2.2 ≤ 2*V := by
    exact_mod_cast (show ((pos x).2:ℤ) ≤ ↑(2*V:ℕ) by rwa [he₂])
  have hl₁ : total a.1*L < total a.1*x.2.1 := by
    exact_mod_cast (show ↑(total a.1*L:ℕ) < ((pos x).1:ℤ) by rwa [he₁])
  have hl₂ : total a.1*x.2.1 ≤ total a.1*(2*L) := by
    exact_mod_cast (show ((pos x).1:ℤ) ≤ ↑(total a.1*(2*L):ℕ) by rwa [he₁])
  have hl : L < x.2.1 := Nat.lt_of_mul_lt_mul_left hl₁
  have hh : x.2.1 ≤ 2*L := Nat.le_of_mul_le_mul_left hl₂ (MinorPieces.size hf a.1).1
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hl, hh⟩, Finset.mem_Ioc.mpr ⟨hs₁, hs₂⟩⟩⟩,
      hu, hc, hu₁, hu₂⟩

theorem encode_decode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {a : Place I P m} (ha : a ∈ places I P m U L V Z g) :
    encode g (decode g a) = a := by
  refine Prod.ext rfl ?_
  exact (congrArg (back g) (decode_pos ha)).trans (back_act hU hV hg a.2)

end BPSW.MinorPlace

#check @BPSW.MinorPlace.clip
#check @BPSW.MinorPlace.encode
#check @BPSW.MinorPlace.decode
#check @BPSW.MinorPlace.places
#check @BPSW.MinorPlace.decode_encode
#check @BPSW.MinorPlace.encode_mem
#check @BPSW.MinorPlace.decode_mem
#check @BPSW.MinorPlace.encode_decode
#print axioms BPSW.MinorPlace.decode_encode
#print axioms BPSW.MinorPlace.encode_mem
#print axioms BPSW.MinorPlace.decode_mem
#print axioms BPSW.MinorPlace.encode_decode
