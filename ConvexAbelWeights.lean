import ConditionalTwistAbel
namespace PowerfulEuclid.RadialLimits
open Finset

theorem weighted_prefix (a:ℕ→ℂ) (r:ℂ) (N:ℕ):
    (∑n∈range (N+1),a n*r^n)=r^N*(∑n∈range (N+1),a n)+
      (1-r)*∑k∈range N,r^k*(∑n∈range (k+1),a n):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ (f:=fun n=>a n*r^n),ih,sum_range_succ (f:=fun k=>r^k*∑n∈range (k+1),a n),
      sum_range_succ (f:=a) (N+1),pow_succ]
    ring

theorem prefix_mass (r:ℝ) (N:ℕ):r^N+(1-r)*∑k∈range N,r^k=1:=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [sum_range_succ,pow_succ];linear_combination ih

theorem weighted_error (a:ℕ→ℂ) (r:ℝ) (N:ℕ) (L:ℂ):
    (∑n∈range (N+1),a n*(r:ℂ)^n)-L=(r:ℂ)^N*((∑n∈range (N+1),a n)-L)+
       (1-(r:ℂ))*∑k∈range N,(r:ℂ)^k*((∑n∈range (k+1),a n)-L):=by
  rw [weighted_prefix]
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  have mass:(r:ℂ)^N+(1-(r:ℂ))*∑k∈range N,(r:ℂ)^k=1:=by exact_mod_cast prefix_mass r N
  linear_combination L*mass

theorem convex_error (a:ℕ→ℂ) (r:ℝ) (hr:0≤r) (ru:r≤1) (N:ℕ) (L:ℂ):
    ‖(∑n∈range (N+1),a n*(r:ℂ)^n)-L‖≤
      r^N*‖(∑n∈range (N+1),a n)-L‖+
       (1-r)*∑k∈range N,r^k*‖(∑n∈range (k+1),a n)-L‖:=by
  rw [weighted_error]
  apply (norm_add_le ..).trans
  have nrm (k:ℕ):‖(r:ℂ)^k‖=r^k:=by rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hr]
  have nr:‖1-(r:ℂ)‖=1-r:=by rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ru)]
  rw [norm_mul,nrm,norm_mul,nr]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ru)
  exact (norm_sum_le ..).trans_eq (Finset.sum_congr rfl (fun k _=>by rw [norm_mul,nrm]))
#print axioms weighted_prefix
#print axioms weighted_error
#print axioms convex_error
end PowerfulEuclid.RadialLimits

