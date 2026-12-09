import AbelPacketApproximation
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
#print axioms bounded_normalized_coeff
#print axioms weight_two_bound
#print axioms explicit_cutoff
end PowerfulEuclid.RadialLimits

