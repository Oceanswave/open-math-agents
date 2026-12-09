import HalfDiskCentralLimit
import AbelIntegralTail
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Asymptotics Filter Finset Topology

noncomputable def twistedCentralSum (b N:ℕ):ℂ :=
  ∑ k∈Icc 0 N,(jacobiSym (k:ℤ) b:ℂ)*((baseCurve ℚ).LFunction k:ℂ)/(k:ℂ)

theorem central_twist_with_rate (estimate:halfDiskEstimate) {b:ℕ} (hb:0<b) :
    ∃ L:ℂ,Tendsto (twistedCentralSum b) atTop (𝓝 L) ∧
      (fun N:ℕ=>twistedCentralSum b N-L) =O[atTop] (fun N:ℕ=>(N:ℝ)^(-(1/6):ℝ)) := by
  obtain ⟨L,H⟩:=ordinary_tail_bound (r:=5/6)
    (c:=fun k:ℕ=>(jacobiSym (k:ℤ) b:ℂ)*((baseCurve ℚ).LFunction k:ℂ))
    (by simp) (by norm_num) (by norm_num) (central_twist_growth estimate hb)
  rw [show (5/6:ℝ)-1= -(1/6) by norm_num] at H
  have decay:Tendsto (fun N:ℕ=>(N:ℝ)^(-(1/6):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0<(1/6:ℝ))).comp tendsto_natCast_atTop_atTop
  exact ⟨L,tendsto_sub_nhds_zero_iff.mp (H.trans_tendsto decay),H⟩

theorem twist_half_plane (estimate:halfDiskEstimate) {b:ℕ} (hb:0<b) (s:ℂ) (hs:5/6<s.re) :
    ∃L:ℂ,Tendsto (fun N:ℕ=>∑k∈range N,(k:ℂ)^(-s)*((jacobiSym (k:ℤ) b:ℂ)*((baseCurve ℚ).LFunction k:ℂ))) atTop (𝓝 L) :=
  ordinary_of_partial_sums (by simp) (by norm_num : 0≤(5/6:ℝ)) (central_twist_growth estimate hb) s hs

#print axioms central_twist_with_rate
#print axioms twist_half_plane
end PowerfulEuclid.CoefficientGrowth.GaussianShells
