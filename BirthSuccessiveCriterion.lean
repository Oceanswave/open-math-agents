import SuccessiveDyadicReturns
import SignedDyadicFans
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

theorem birth_gives_cubic_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {m j : ℕ} (fit : j<2^m)
    (low : 5*2^(m+1)<12*(2*j+1)) (high : 7*(2*j+1)<3*2^(m+1))
    (small : (2*((m+1:ℕ):ℤ)+4)*(den (m+1) (2*j+1):ℤ)*|fanResidual (m+1) (2*j)| < (2:ℤ)^(m+1)) :
    let y:=((2*j+1:ℕ):ℝ)/2^(m+1)
    |f y-y|<1/(8*((2:ℝ)^(m+1))^3) := by
  have cop: (2*j+1).Coprime (2^(m+1)) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right _
  have fan:=small_residual_suffices fit cop low high small
  have code:=fan.2.2.2.2
  have cap:2*j+1<2^(m+1):=by rw [pow_succ];omega
  have ff:=(dyadic_fan_gap hf (n:=m+1) (i:=2*j) cap).mpr code
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ff

theorem quadratic_gives_next {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n)
    (small : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|≤1/((2:ℝ)^n)^2) :
    ∃ P N:ℕ, P%2=1 ∧ P<2^N ∧ f ((j:ℝ)/2^n)=(P:ℝ)/2^N ∧ |f ((P:ℝ)/2^N)-(P:ℝ)/2^N|<1/(2:ℝ)^N := by
  let v:=Orbit.question j (2^n)
  obtain ⟨_,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  have eq:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  refine ⟨v.1,v.2,po,sz,eq,?_⟩
  obtain ⟨sum,_,_⟩:=parents hf depth odd js
  have l:=positive v.2 (v.1-1);have r:=positive v.2 (v.1+1)
  change den v.2 (v.1-1)+den v.2 (v.1+1)=2^n at sum
  change 0<den v.2 (v.1-1) at l;change 0<den v.2 (v.1+1) at r
  have d:forwardDen n j<2^n:=by
    change (if 0 ≤ signedNumerator n j then den v.2 (v.1+1) else den v.2 (v.1-1))<2^n
    split <;> omega
  have dr:(forwardDen n j:ℝ)<2^n:=by exact_mod_cast d
  have z:=scaled_return_iff hf depth odd js 0
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,add_zero] at z
  have pos:0<(2:ℝ)^n:=by positivity
  have s:normalizedStep f n j≤1/(2:ℝ)^n:=by
    unfold normalizedStep
    calc _ ≤ (2:ℝ)^n*(1/((2:ℝ)^n)^2):=mul_le_mul_of_nonneg_left small pos.le
         _ = _ :=by field_simp
  have sp:0≤(forwardDen n j:ℝ):=by positivity
  have cc: (forwardDen n j:ℝ)*(1/(2:ℝ)^n)<1:=by rw [←div_eq_mul_one_div];exact (div_lt_one pos).mpr dr
  have near_:=z.mpr ((mul_le_mul_of_nonneg_left s sp).trans_lt cc)
  apply (lt_div_iff₀ (by positivity)).mpr
  simpa only [normalizedStep,mul_comm] using near_

#print axioms birth_gives_cubic_step
#print axioms quadratic_gives_next
end MinkowskiSeparation.Stern

