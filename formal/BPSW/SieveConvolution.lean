import BPSW.SieveVaughan
import BPSW.SieveBilinear

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive

namespace BPSW.SieveConvolution

variable {a b Y U : ℕ}

noncomputable def coeff (x : AF) (n : ℕ) : ℂ := ↑(x n)

noncomputable def raw (x : AF) (a b : ℕ) (i : Packet) :=
  ∑ n ∈ Finset.Ioc a b, weight (coeff x) i n

theorem expand (x y : AF) (i : Packet) (hb : b ≤ Y) (a : ℕ) :
    raw (x*y) a b i = window (coeff x) (coeff y) 0 Y a b i := by
  let I := Finset.Ioc 0 Y
  let T := Finset.Ioc a b
  let f (z : ℕ × ℕ) := weight (coeff x) i z.1 * weight (coeff y) i z.2
  have he (k : ℕ) (hk : k ∈ T) : k.divisorsAntidiagonal =
      (I ×ˢ I).filter fun z => z.1 * z.2 = k := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hk
    have hp : 0 < k := by omega
    ext z
    rw [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hz,_⟩
      have h1 : z.1 ∣ k := ⟨z.2,hz.symm⟩
      have h2 : z.2 ∣ k := ⟨z.1,by rw [mul_comm,hz]⟩
      have hm (n : ℕ) (hn : n ∣ k) : n ∈ I := Finset.mem_Ioc.mpr
        ⟨Nat.pos_of_dvd_of_pos hn hp,(Nat.le_of_dvd hp hn).trans (hu.trans hb)⟩
      exact ⟨⟨hm _ h1,hm _ h2⟩,hz⟩
    · exact fun hz => ⟨hz.2,hp.ne'⟩
  have hw (k : ℕ) (hk : k ∈ T) :
      weight (coeff (x*y)) i k = ∑ z ∈ I ×ˢ I, if z.1*z.2 = k then f z else 0 := by
    rw [← Finset.sum_filter, ← he k hk]
    unfold weight coeff
    rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [← h]
    simp only [f,weight,coeff,Nat.cast_mul,mul_inv_rev,Complex.ofReal_mul,map_mul]
    ring
  unfold raw
  rw [Finset.sum_congr (s₂ := T) rfl hw, Finset.sum_comm, Finset.sum_product]
  unfold window
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp [T,f]

theorem long (i : Packet) (hb : b ≤ Y) (a U : ℕ) :
    raw (longMu U * longLambda U) a b i =
      window (coeff (longMu U)) (coeff (longLambda U)) U Y a b i := by
  rw [expand _ _ i hb]
  unfold window
  have hs : Finset.Ioc U Y ⊆ Finset.Ioc 0 Y :=
    fun m hm => Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1,
      (Finset.mem_Ioc.mp hm).2⟩
  symm
  refine (Finset.sum_congr rfl (fun m _ => Finset.sum_subset hs ?_)).trans
    (Finset.sum_subset hs ?_)
  · intro m hm hn
    have hu : m ≤ U := le_of_not_gt fun h => hn
      (Finset.mem_Ioc.mpr ⟨h,(Finset.mem_Ioc.mp hm).2⟩)
    simp [weight, coeff, longLambda_zero hu]
  · intro n hn hnot
    have hu : n ≤ U := le_of_not_gt fun h => hnot
      (Finset.mem_Ioc.mpr ⟨h,(Finset.mem_Ioc.mp hn).2⟩)
    simp [weight, coeff, longMu_zero hu]

end BPSW.SieveConvolution

#check @BPSW.SieveConvolution.expand
#check @BPSW.SieveConvolution.long
#print axioms BPSW.SieveConvolution.expand
#print axioms BPSW.SieveConvolution.long
