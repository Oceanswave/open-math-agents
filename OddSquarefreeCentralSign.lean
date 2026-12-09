import NegativeTwistCentralZero
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset PowerfulEuclid.TwistSymbols PowerfulEuclid.RadialLimits

theorem negative_ordinary_central_zero {b k:ℕ} [NeZero b] (eq:b=4*k+3) (sq:Squarefree b)
    {L:ℂ}
    (ord:Tendsto (fun k=>∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n) atTop (𝓝 L)):
    L=0:=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall (fun m=>?_)⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  have A:=(Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ord).comp (Filter.tendsto_map.comp R)
  have E:L=radialValue (jacChar b):=by
    apply tendsto_nhds_unique A
    apply (all_radial_cusps (jacChar b)).congr
    intro m
    apply tsum_congr;intro n
    simp [jacChar_nat,r]
  exact E.trans (negative_twist_central_zero eq sq)
theorem odd_squarefree_radial_signs {b:ℕ} [NeZero b] (O:b%2=1) (S:Squarefree b):
    radialValue (jacChar b)=if b%4=1 then 2*periodicPrimitive (jacChar b) (twistScale b) else 0:=by
  by_cases E:b%4=1
  · rw [if_pos E];exact squarefree_accelerated_twist_radial_value (k:=b/4) (by omega) S
  · rw [if_neg E];exact negative_twist_central_zero (k:=b/4) (by omega) S
#print axioms negative_ordinary_central_zero
#print axioms odd_squarefree_radial_signs
end PowerfulEuclid.CoefficientGrowth.GaussianShells
