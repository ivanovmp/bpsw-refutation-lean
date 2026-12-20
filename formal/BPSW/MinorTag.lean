import BPSW.BandFamily
import BPSW.TagChoice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice

namespace BPSW.MinorTag

variable {J b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem is_prime (h : Family J b I P) (f : Tags I P) (i : ↥I) :
    Nat.Prime (f i).val :=
  (Finset.mem_filter.mp (h.band i i.property (f i).property)).2

theorem product_dvd_iff (h : Family J b I P) (f : Tags I P) (p : ℕ)
    (hp : p.Prime) : p ∣ product f ↔ ∃ i, p = (f i).val := by
  constructor
  · intro hd
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (f i).val)).mp hd
    exact ⟨i, ((Nat.dvd_prime (is_prime h f i)).mp hi).resolve_left hp.ne_one⟩
  · rintro ⟨i, rfl⟩
    exact Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ i)

theorem coprime_iff (h : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (f g : Tags I P) :
    (product f).Coprime (product g) ↔ ∀ i, f i ≠ g i := by
  constructor
  · intro hc i he
    have hv : (f i).val = (g i).val := congrArg Subtype.val he
    apply (Nat.Prime.not_coprime_iff_dvd.mpr ?_) hc
    exact ⟨(f i).val, is_prime h f i,
      (product_dvd_iff h f _ (is_prime h f i)).mpr ⟨i, rfl⟩,
      (product_dvd_iff h g _ (is_prime h f i)).mpr ⟨i, hv⟩⟩
  · intro hn
    by_contra hc
    obtain ⟨q, hq, hf, hg'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨i, hi⟩ := (product_dvd_iff h f q hq).mp hf
    obtain ⟨j, hj⟩ := (product_dvd_iff h g q hq).mp hg'
    have he : (f i).val = (g j).val := hi.symm.trans hj
    have hij : i = j := by
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (BandFamily.disjoint h hg i.property j.property hne)
        (f i).property (he.symm ▸ (g j).property)
    subst j
    exact hn i (Subtype.ext he)

end BPSW.MinorTag

#check @BPSW.MinorTag.is_prime
#check @BPSW.MinorTag.product_dvd_iff
#check @BPSW.MinorTag.coprime_iff
#print axioms BPSW.MinorTag.is_prime
#print axioms BPSW.MinorTag.product_dvd_iff
#print axioms BPSW.MinorTag.coprime_iff
