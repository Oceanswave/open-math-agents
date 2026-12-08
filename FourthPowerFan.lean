import ExceptionalDerivativeCharts
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

/-- A fourth-power neighborhood of p/q gains every fixed power of a dyadic denominator,
    once q exceeds an explicit linear threshold in the requested power. -/
theorem fourth_power_fan {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q N m:ℕ}
    (pp:0 < p) (pq:p < q) (cop:p.Coprime q) (level:N ≤ q) (large:8*m+10 ≤ q)
    {y:ℝ} (unit:y∈Icc (0:ℝ) 1) (near:|y-(p:ℝ)/q| < 2/(q:ℝ)^4):
    |f y-f ((p:ℝ)/q)| ≤ 1/(2*((2:ℝ)^N)^(4*m+1)):=by
  obtain ⟨n,j,sz,birth,denom⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz denom
  let t:=(4*m+2)*q+1
  have qr:0 < (q:ℝ):=by exact_mod_cast pp.trans pq
  have size:2*(t+1) ≤ q^2:=by
    have prod:=Nat.mul_le_mul_right q large
    dsimp only [t]
    nlinarith only [prod,large,Nat.zero_le m]
  have scale:2*(q:ℝ)^2*(t+1) ≤ (q:ℝ)^4:=by
    have z:=Nat.mul_le_mul_left (q^2) size
    exact_mod_cast (show 2*q^2*(t+1) ≤ q^4 by nlinarith only [z])
  have nb:|y-point (n+1) (2*j+1)| < 1/((q:ℝ)^2*(t+1)):=by
    rw [birth]
    exact near.trans_le ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [scale]))
  have flat:=flat_near_vertex hf fit denom ld rd unit t nb
  rw [birth] at flat
  have indices:1+N*(4*m+1) ≤ n+1+t:=by
    have d:=Nat.mul_le_mul_right (4*m+1) level
    dsimp only [t]
    nlinarith only [d,Nat.zero_le n,Nat.zero_le q]
  have pow:2*((2:ℝ)^N)^(4*m+1) ≤ (2:ℝ)^(n+1+t):=by
    rw [←pow_mul]
    calc
      2*(2:ℝ)^(N*(4*m+1)) = 2^(1+N*(4*m+1)):=by rw [pow_add,pow_one]
      _ ≤ _:=pow_le_pow_right₀ (by norm_num) indices
  apply (le_div_iff₀ (by positivity)).mpr
  have scaled:=mul_le_mul_of_nonneg_right pow (abs_nonneg (f y-f ((p:ℝ)/q)))
  nlinarith only [flat,scaled]

#print axioms fourth_power_fan
end MinkowskiSeparation.MixedGrowth

