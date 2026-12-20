import BPSW.NumberRoom

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

namespace BPSW.NumberCheck

open BPSW.PrimeStage BPSW.SieveDyadic

/-- Arithmetic hypotheses for the master check at the specified dyadic parameters. -/
structure Fit {X T Z U B H W v z : ℕ} (x : Scalars X T Z U B H W)
    (a : CleanScale.Plan x v z) (b k s j u α τ i t C H₂ : ℕ) : Prop where
  target_eq : x.target = (x.t : ℝ)
  step_eq : a.t = 2^τ
  error_eq : a.e = 3*(x.t : ℝ)/(x.qmax : ℝ)^64
  zeta_eq : a.ζ = 1/(x.qmax : ℝ)^128
  quota_eq : a.quota = (↑(2^(v^8-i*t) : ℕ) : ℝ)
  order_eq : x.K = C*k
  order_pos : 0 < x.K
  b_pos : 0 < b
  s_pos : 0 < s
  amplification : x.a*(2*x.G+1)*(↑(4000*b*s : ℕ) : ℝ) ≤ (↑(2^α : ℕ) : ℝ)
  amplification_le : 2^α ≤ Z
  power : X^j ≤ Z^u
  diagonal : X^((x.K+1)*(4000*b*s))*j^j ≤ x.t^j
  ceiling : CleanNeeds.ceiling x ≤ 2^v
  gap_height : 2*bits v ≤ τ*b*k
  gap_amplification : α*((x.K+1)*(4000*b*s)) ≤ τ*b*k*s
  gap_rest : 6+v+2*j+u ≤ τ*b*k*s
  lower_height : 2*v^7 ≤ k
  lower_time : t ≤ k
  lower_base : 2^(4*b+2*C+i+7) ≤ H₂
  lower_amplification : H₂^k ≤ (4000*b*s)^a.k
  small : 12*a.t*(4*b*k)*s ≤ x.qmax^64
  width_pos : 1 ≤ x.D
  room_time : 100*k ≤ x.t
  room_slots : x.s+1 ≤ k
  room_trim : x.m ≤ k
  room_degree : x.degree*(100*x.D*k) ≤ x.t
  room_qmax : 2 ≤ x.qmax

/-- Assemble the exact master witness from its numerical premises. -/
theorem build {X T Z U B H W v z : ℕ} {x : Scalars X T Z U B H W}
    {a : CleanScale.Plan x v z} {b k s j u α τ i t C H₂ : ℕ}
    (fit : Fit x a b k s j u α τ i t C H₂) : Nonempty (CleanMaster.Check a) := by
  let L : ℕ := 4000*b*s
  let M := (x.K+1)*L
  let N := (2 : ℕ)^(4*b*k)*2^(2*x.K)
  have hL : 0 < L := by
    dsimp [L]
    exact Nat.mul_pos (Nat.mul_pos (by decide) fit.b_pos) fit.s_pos
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hZ : 0 < Z := (pow_pos (by decide : 0 < (2 : ℕ)) α).trans_le fit.amplification_le
  have hZ' : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  have hA : (↑(2^α : ℕ) : ℝ) ≤ Z := Nat.cast_le.mpr fit.amplification_le
  have hk : 0 < k := by
    have hp := fit.order_pos
    rw [fit.order_eq] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hlo : 64*hi v*N ≤ 2^(v^8-i*t)*L^a.k := by
    dsimp [hi, bits, N, L]
    rw [fit.order_eq]
    exact NumberMasterGap.lower fit.lower_height hk fit.lower_time fit.lower_base fit.lower_amplification
  refine ⟨{
    rate := 1/(L : ℝ)
    pos := div_pos (by norm_num) hL'
    le := (div_le_iff₀ hL').mpr (by simpa only [one_mul] using
      (show (1 : ℝ) ≤ L by exact_mod_cast hL))
    thin := ?_
    A := 2^α
    ha := Nat.one_le_pow _ _ (by decide)
    hp := ?_
    K := M
    j := j
    u := u
    hpow := fit.power
    diag := fit.diagonal
    B := 2*x.K
    h := 4*b*k
    s := s
    gap := ?_
    g := 2^(2*x.K)
    N := N
    del := k
    hq := ?_
    hB := Nat.mul_pos (by decide) fit.order_pos
    hD := by omega
    hbin := NumberMaster.hbin fit.order_pos
    hsmall := ?_
    lower := ?_
    need := NumberMaster.need x.K (4*b*k)
    count := NumberMaster.count hL x.K
    room := ?_
  }⟩
  · apply (div_le_div_iff₀ hZ' hL').mpr
    rw [one_mul]
    exact fit.amplification.trans hA
  · rw [mul_one_div]
    exact (le_div_iff₀ hL').mpr fit.amplification
  · rw [fit.step_eq]
    exact NumberMasterGap.gap fit.ceiling fit.gap_height fit.gap_amplification fit.gap_rest
  · rw [fit.quota_eq]
    positivity
  · rw [fit.error_eq]
    exact NumberRoom.hsmall fit.small
  · rw [fit.quota_eq]
    exact NumberMaster.lower fit.b_pos fit.s_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) hlo
  · rw [CleanScale.cap, fit.target_eq, fit.zeta_eq]
    exact NumberRoom.room fit.width_pos fit.room_time fit.room_slots fit.room_trim
      fit.room_degree fit.room_qmax

end BPSW.NumberCheck

#check @BPSW.NumberCheck.build
#print axioms BPSW.NumberCheck.build
