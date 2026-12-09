import AllCuspRadialLimits
open private PowerfulEuclid.CoefficientGrowth.GaussianShells.summable_primitive from PositiveCentralPeriod
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset Filter Topology Set Real

noncomputable def additiveWeight (b:ℕ) [NeZero b] (a:ℤ) (k:ZMod b):ℂ:=ZMod.stdAddChar (k*(a:ZMod b))
noncomputable def dampedWeight (b:ℕ) [NeZero b] (a:ℤ) (t:ℝ) (n:ℕ):ℂ:=
  cuspWeight b a n*(exp (-t*n):ℝ)
noncomputable def cuspRadial (b:ℕ) [NeZero b] (a:ℤ):ℂ:=radialValue (additiveWeight b a)

theorem damped_weight_tends (b:ℕ) [NeZero b] (a:ℤ) {t:ℝ} (tp:0<t):
    Tendsto (weightedSum (dampedWeight b a t)) atTop (𝓝 (periodicPrimitive (additiveWeight b a) t)):=by
  let w:=additiveWeight b a
  let C:=∑j:ZMod b,‖w j‖
  have bounded (n:ℕ):‖w (n:ZMod b)‖≤C:=single_le_sum (fun _ _=>norm_nonneg _) (mem_univ _)
  have A:=((PowerfulEuclid.CoefficientGrowth.GaussianShells.summable_primitive tp).norm).mul_left C
  have sum:Summable (fun n:ℕ=>w (n:ZMod b)*((heatCoeff n/n)*exp (-t*n):ℝ)):=by
    apply A.of_norm_bounded
    intro n
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (bounded n) (norm_nonneg _)
  apply sum.hasSum.tendsto_sum_nat.congr
  intro N
  apply sum_congr rfl
  intro n _
  simp [w,additiveWeight,dampedWeight,cuspWeight,heatCoeff,seriesTerm,mul_assoc,mul_comm,mul_left_comm]

theorem damped_hecke_finite {p:ℕ} (prime:p.Prime) (odd:p≠2) [NeZero p]
    (b:ℕ) [NeZero b] (a:ℤ) (t:ℝ) (N:ℕ):
    (∑j:ZMod p,weightedSum (dampedWeight (p*b) (a+j.val*b) (t/p)) (p*(p*N)))+
      weightedSum (dampedWeight b ((p:ℤ)*a) ((p:ℝ)*t)) N=
      (arithmeticTrace p:ℂ)*weightedSum (dampedWeight b a t) (p*N):=by
  rw [←distribution_finite prime odd (dampedWeight b a t) N]
  congr 1
  · unfold weightedSum
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [dampedWeight,←sum_mul,coset_weight_sum]
    by_cases d:p∣n
    · obtain ⟨k,rfl⟩:=d
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ prime.pos,Nat.cast_mul]
      rw [show -(t/p)*((p:ℝ)*k)= -t*k by field_simp [show (p:ℝ)≠0 by exact_mod_cast prime.ne_zero]]
      ring
    · simp [d]
  · apply sum_congr rfl
    intro n _
    simp [dampedWeight,cuspWeight,mul_comm,mul_left_comm,mul_assoc]

theorem positive_heat_hecke {p:ℕ} (prime:p.Prime) (odd:p≠2) [NeZero p]
    (b:ℕ) [NeZero b] (a:ℤ) {t:ℝ} (tp:0<t):
    (∑j:ZMod p,periodicPrimitive (additiveWeight (p*b) (a+j.val*b)) (t/p))+
      periodicPrimitive (additiveWeight b ((p:ℤ)*a)) ((p:ℝ)*t)=
      (arithmeticTrace p:ℂ)*periodicPrimitive (additiveWeight b a) t:=by
  have P:0<(p:ℝ):=by exact_mod_cast prime.pos
  have T:Tendsto (fun n:ℕ=>p*n) atTop atTop:=tendsto_atTop_mono (f:=id) (fun n=>Nat.le_mul_of_pos_left n prime.pos) tendsto_id
  have lefts:=tendsto_finsetSum (s:=Finset.univ) (fun (j:ZMod p) _ =>
    (damped_weight_tends (p*b) (a+j.val*b) (div_pos tp P)).comp (T.comp T))
  have L:=lefts.add (damped_weight_tends b ((p:ℤ)*a) (mul_pos P tp))
  have R:=((damped_weight_tends b a tp).comp T).const_mul (arithmeticTrace p:ℂ)
  exact tendsto_nhds_unique (L.congr (damped_hecke_finite prime odd b a t)) R

private theorem positive_scale {c:ℝ} (cp:0<c):Tendsto (fun t:ℝ=>c*t) (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  have I:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨by simpa using I.const_mul c,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos cp ht

theorem radial_hecke {p:ℕ} (prime:p.Prime) (odd:p≠2) [NeZero p]
    (b:ℕ) [NeZero b] (a:ℤ):
    (∑j:ZMod p,cuspRadial (p*b) (a+j.val*b)) + cuspRadial b ((p:ℤ)*a) =
      (arithmeticTrace p:ℂ)*cuspRadial b a:=by
  have P:0<(p:ℝ):=by exact_mod_cast prime.pos
  have div_:Tendsto (fun t:ℝ=>t/p) (𝓝[>] 0) (𝓝[>] 0):=by
    simpa only [div_eq_inv_mul] using positive_scale (inv_pos.mpr P)
  have lefts:=tendsto_finsetSum (s:=Finset.univ) (fun (j:ZMod p) _=>
    (primitive_at_cusp (additiveWeight (p*b) (a+j.val*b))).comp div_)
  have L:=lefts.add ((primitive_at_cusp (additiveWeight b ((p:ℤ)*a))).comp (positive_scale P))
  have R:=(primitive_at_cusp (additiveWeight b a)).const_mul (arithmeticTrace p:ℂ)
  apply tendsto_nhds_unique (L.congr' _) R
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact positive_heat_hecke prime odd b a ht

#print axioms damped_hecke_finite
#print axioms positive_heat_hecke
#print axioms radial_hecke
end PowerfulEuclid.CoefficientGrowth.GaussianShells
