import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Identify the ordinary central quadratic twist series with its square-truncated radial limit by conditional Abel convergence. Credit: @Oceanswave. -/
namespace PowerfulEuclid.RadialLimits
open Finset Filter Topology
noncomputable def radius (m:ℕ):ℝ:=(m:ℝ)/(m+1)
def length (m:ℕ):ℕ:=(m+1)^2

theorem damping (m n s:ℕ) (late:length m≤n):
    radius m^n*(n:ℝ)^s≤((2*s).factorial:ℝ):=by
  let M:ℝ:=(m:ℝ)+1
  let x:ℝ:=n/M
  have Mp:0<M:=by dsimp [M];positivity
  have np:0<n:=lt_of_lt_of_le (by dsimp [length];positivity) late
  have Np:0<(n:ℝ):=by exact_mod_cast np
  have X:0≤x:=by dsimp [x];positivity
  have cut:M^2≤(n:ℝ):=by dsimp [M];exact_mod_cast late
  have comp:(n:ℝ)≤x^2:=by
    rw [show x=(n:ℝ)/M from rfl,div_pow,le_div_iff₀ (sq_pos_of_pos Mp)]
    nlinarith only [mul_le_mul_of_nonneg_left cut Np.le]
  have poly:(n:ℝ)^s≤x^(2*s):=by rw [pow_mul];exact pow_le_pow_left₀ Np.le comp s
  have rad:radius m=1-1/M:=by dsimp [radius,M];field_simp;ring
  have damp:radius m^n≤Real.exp (-x):=by
    have le:=pow_le_pow_left₀ (show 0≤radius m by dsimp [radius];positivity) (rad ▸ Real.one_sub_le_exp_neg (1/M)) n
    rw [←Real.exp_nat_mul] at le
    simpa only [x,mul_neg,mul_one_div] using le
  calc
    radius m^n*(n:ℝ)^s≤Real.exp (-x)*x^(2*s):=
      mul_le_mul damp poly (by positivity) (Real.exp_nonneg _)
    _≤((2*s).factorial:ℝ):=by
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      have e:=(div_le_iff₀ (show 0<((2*s).factorial:ℝ) by positivity)).mp (Real.pow_div_factorial_le_exp x X (2*s))
      linarith only [e]

noncomputable def damped (a:ℕ→ℂ) (m n:ℕ):ℂ:=a n*(radius m:ℂ)^n
noncomputable def tail (a:ℕ→ℂ) (m n:ℕ):ℂ:=if n<length m then 0 else damped a m n

theorem tail_bound {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) (m n:ℕ):
    ‖tail a m n‖≤(C*((2*(k+2)).factorial:ℝ))*((n:ℝ)^2)⁻¹:=by
  unfold tail
  split
  · rw [norm_zero];positivity
  · rename_i late
    have le:length m≤n:=by omega
    have pos:0<n:=lt_of_lt_of_le (by dsimp [length];positivity) le
    have np:0<(n:ℝ):=by exact_mod_cast pos
    have d:=damping m n (k+2) le
    rw [pow_add] at d
    rw [damped,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤radius m by dsimp [radius];positivity)]
    rw [←div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos np)]
    calc
      ‖a n‖*radius m^n*(n:ℝ)^2 ≤ (C*(n:ℝ)^k)*radius m^n*(n:ℝ)^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (poly n pos) (pow_nonneg (by dsimp [radius];positivity) _)) (sq_nonneg _)
      _ = C*(radius m^n*((n:ℝ)^k*(n:ℝ)^2)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left d cpos

theorem tail_tends_to_zero {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k):
    Tendsto (fun m=>∑'n:ℕ,tail a m n) atTop (𝓝 0):=by
  have bound:Summable (fun n:ℕ=>(C*((2*(k+2)).factorial:ℝ))*((n:ℝ)^2)⁻¹):=
    (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).mul_left _
  have term (n:ℕ):Tendsto (fun m=>tail a m n) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have lt:n<length m:=by unfold length;nlinarith only [hm,Nat.zero_le (m*m)]
    simp [tail,lt]
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence bound term
    (Eventually.of_forall (fun m n=>tail_bound cpos poly m n))
end PowerfulEuclid.RadialLimits
namespace PowerfulEuclid.RadialLimits
open Filter Finset Topology

theorem finite_plus_tail {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) (m:ℕ):
    (∑n∈range (length m),damped a m n)+(∑'n,tail a m n)=∑'n,damped a m n:=by
  let finite:=fun n=>if n<length m then damped a m n else 0
  have prefix_:HasSum finite (∑n∈range (length m),damped a m n):=by
    have hs:HasSum finite (∑n∈range (length m),finite n):=hasSum_sum_of_ne_finset_zero (s:=range (length m)) (f:=finite) (fun i hi=>by simpa [finite,mem_range] using (if_neg (show ¬i<length m by simpa only [mem_range] using hi):finite i=0))
    convert hs using 1
    apply Finset.sum_congr rfl
    intro i hi;simp [finite,mem_range.mp hi]
  have bound:Summable (fun n:ℕ=>(C*((2*(k+2)).factorial:ℝ))*((n:ℝ)^2)⁻¹):=
    (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).mul_left _
  have rest:=bound.of_norm_bounded (tail_bound cpos poly m)
  have eq:∀n,damped a m n=finite n+tail a m n:=by
    intro n;by_cases hn:n<length m <;> simp [finite,tail,hn]
  exact ((prefix_.add rest.hasSum).congr_fun eq).tsum_eq.symm

end PowerfulEuclid.RadialLimits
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
end PowerfulEuclid.RadialLimits

theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3:=fun _ _ h=>PowerfulEuclid.RadialLimits.conditional_cutoff h
