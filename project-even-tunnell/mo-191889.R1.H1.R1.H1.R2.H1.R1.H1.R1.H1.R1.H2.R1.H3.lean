import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-! Replace the square cutoff at radius m/(m+1) by full radial series using a polynomial coefficient bound and an absolutely summable uniform tail. Credit: @Oceanswave. -/
namespace PowerfulEuclid.TwistSymbols
open Finset ZMod
noncomputable def packet {b:ℕ} [NeZero b] (c:ℕ→ℂ) (k:ℕ) (a:ZMod b):ℂ:=
  ∑n∈range k,c n*stdAddChar ((n:ZMod b)*a)
noncomputable def centralPacket (b:ℕ) (c:ℕ→ℂ) (k:ℕ):ℂ:=
  ∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*c n
noncomputable def plusPart {b:ℕ} [NeZero b] (P:ZMod b→ℂ) (a:ZMod b):ℂ:=(P a+P (-a))/2

end PowerfulEuclid.TwistSymbols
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
open Filter Finset Topology ZMod PowerfulEuclid.TwistSymbols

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

noncomputable def cuspSeries {b:ℕ} [NeZero b] (a:ℕ→ℂ) (m:ℕ) (j:ZMod b):ℂ:=
  ∑'n,damped (fun n=>a n*stdAddChar ((n:ZMod b)*j)) m n

theorem cutoff_error {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) {b:ℕ} [NeZero b] (j:ZMod b):
    Tendsto (fun m=>cuspSeries a m j-packet (damped a m) (length m) j) atTop (𝓝 0):=by
  let v:=fun n:ℕ=>a n*stdAddChar ((n:ZMod b)*j)
  have norm (n):‖v n‖=‖a n‖:=by simp [v,ZMod.stdAddChar_apply,Circle.norm_coe]
  have pl (n:ℕ) (p:0<n):‖v n‖≤C*(n:ℝ)^k:=(norm n).trans_le (poly n p)
  apply (tail_tends_to_zero cpos pl).congr
  intro m
  have prefix_: (∑n∈range (length m),damped v m n)=packet (damped a m) (length m) j:=by
    apply Finset.sum_congr rfl
    intro n _;dsimp [v,damped];ring
  have e:=finite_plus_tail cpos pl m
  rw [prefix_] at e
  exact eq_sub_of_add_eq' e

theorem reflected_cutoff {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) {b:ℕ} [NeZero b] (j:ZMod b) {z:ℂ}
    (full:Tendsto (fun m=>plusPart (cuspSeries a m) j) atTop (𝓝 z)):
    Tendsto (fun m=>plusPart (packet (damped a m) (length m)) j) atTop (𝓝 z):=by
  have err:=((cutoff_error cpos poly j).add (cutoff_error cpos poly (-j))).div_const (2:ℂ)
  have h:=full.sub err
  simpa only [zero_add,zero_div,sub_zero] using h.congr (fun m=>by dsimp [plusPart];ring)
end PowerfulEuclid.RadialLimits
namespace PowerfulEuclid.RadialLimits
open Filter Finset Topology ZMod Asymptotics

theorem bounded_normalized_coeff {A:ℕ→ℂ} (growth:A =O[atTop] (fun n:ℕ=>(n:ℝ))):
    ∃C:ℝ,0≤C ∧ ∀n:ℕ,0<n → ‖A n/(n:ℂ)‖≤C:=by
  obtain ⟨c,hc,h⟩:=growth.exists_pos
  obtain ⟨N,H⟩:=eventually_atTop.mp h.bound
  let S:=∑n∈range N,‖A n/(n:ℂ)‖
  have S₀:0≤S:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨max c S,hc.le.trans (le_max_left ..),?_⟩
  intro n pos
  by_cases early:n<N
  · apply le_trans _ (le_max_right ..)
    exact Finset.single_le_sum (f:=fun n:ℕ=>‖A n/(n:ℂ)‖) (fun _ _=>norm_nonneg _) (mem_range.mpr early)
  · apply le_trans _ (le_max_left ..)
    have g:=H n (by omega)
    simpa only [norm_div,Complex.norm_natCast,div_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast pos),Real.norm_natCast] using g

theorem weight_two_bound {Γ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F:Type*}
    [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2] (f:F):
    ∃C:ℝ,0≤C ∧ ∀n:ℕ,0<n → ‖(UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff n/(n:ℂ)‖≤C:=by
  apply bounded_normalized_coeff
  simpa only [Int.cast_ofNat,show (2:ℝ)/2=1 by norm_num,Real.rpow_one] using CuspFormClass.qExpansion_isBigO f

theorem explicit_cutoff {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) {b:ℕ} [NeZero b] (j:ZMod b) {z:ℂ}:
    let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n
    let V:=fun (m:ℕ) (v:ZMod b)=>∑'n,u m n*stdAddChar ((n:ZMod b)*v)
    let P:=fun (m:ℕ) (v:ZMod b)=>∑n∈range ((m+1)^2),u m n*stdAddChar ((n:ZMod b)*v)
    Tendsto (fun m=>(V m j+V m (-j))/2) atTop (𝓝 z) →
      Tendsto (fun m=>(P m j+P m (-j))/2) atTop (𝓝 z):=by
  dsimp only
  intro h
  have rad (m:ℕ):(radius m:ℂ)=(m:ℂ)/(m+1):=by simp [radius]
  have F (m:ℕ) (v:ZMod b):cuspSeries a m v=∑'n,(a n*((m:ℂ)/(m+1))^n)*stdAddChar ((n:ZMod b)*v):=by
    apply tsum_congr
    intro n
    simp only [damped,rad]
    ring
  have H:Tendsto (fun m=>PowerfulEuclid.TwistSymbols.plusPart (cuspSeries a m) j) atTop (𝓝 z):=by
    simpa only [PowerfulEuclid.TwistSymbols.plusPart,F] using h
  simpa only [PowerfulEuclid.TwistSymbols.plusPart,PowerfulEuclid.TwistSymbols.packet,damped,rad,length] using reflected_cutoff cpos poly j H
end PowerfulEuclid.RadialLimits

open PowerfulEuclid.RadialLimits
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H3:=by
  rintro a ⟨C,k,h,hk⟩ b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro j z
  exact explicit_cutoff h hk j
