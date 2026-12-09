import AbelPacketApproximation
import Mathlib.Analysis.Complex.AbelLimit
namespace PowerfulEuclid.RadialLimits
open Finset Filter Topology

theorem conditional_cutoff {a:ℕ→ℂ} {L:ℂ}
    (converges:Tendsto (fun k=>∑n∈range k,a n) atTop (𝓝 L)):
    Tendsto (fun m=>∑n∈range ((m+1)^2),a n*((m:ℂ)/(m+1))^n) atTop (𝓝 L):=by
  let S:=fun k=>∑n∈range k,a n
  obtain ⟨C,bd⟩:=(Metric.isBounded_range_of_tendsto S converges).exists_norm_le
  have bnd (k:ℕ):‖S k‖≤C:=bd _ ⟨k,rfl⟩
  have nonneg:0≤C:=(norm_nonneg _).trans (bnd 0)
  have pl (n:ℕ) (_:0<n):‖a n‖≤(2*C)*(n:ℝ)^0:=by
    have eq:a n=S (n+1)-S n:=by simp [S,sum_range_succ]
    simpa only [pow_zero,mul_one,two_mul] using le_trans (eq ▸ norm_sub_le _ _) (add_le_add (bnd (n+1)) (bnd n))
  have radial:Tendsto radius atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall (fun m=>?_)⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  have ac:=Complex.tendsto_tsum_powerSeries_nhdsWithin_lt converges
  have full:Tendsto (fun m=>∑'n,damped a m n) atTop (𝓝 L):=
    ac.comp (Filter.tendsto_map.comp radial)
  have van:=tail_tends_to_zero (by positivity : 0≤2*C) pl
  have diff:=full.sub van
  rw [sub_zero] at diff
  refine diff.congr (fun m=>?_)
  have split:=finite_plus_tail (by positivity : 0≤2*C) pl m
  have eq:(∑'n,damped a m n)-(∑'n,tail a m n)=∑n∈range (length m),damped a m n:=by
    rw [←split,add_sub_cancel_right]
  simpa only [damped,radius,length,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] using eq

theorem conditional_identification {a:ℕ→ℂ} {L V:ℂ}
    (ordinary:Tendsto (fun k=>∑n∈range k,a n) atTop (𝓝 L))
    (radial:Tendsto (fun m=>∑n∈range ((m+1)^2),a n*((m:ℂ)/(m+1))^n) atTop (𝓝 V)):V=L:=
  tendsto_nhds_unique radial (conditional_cutoff ordinary)
#print axioms conditional_cutoff
#print axioms conditional_identification
end PowerfulEuclid.RadialLimits

