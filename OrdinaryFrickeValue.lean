import AcceleratedTwistPeriod
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset PowerfulEuclid.TwistSymbols PowerfulEuclid.RadialLimits

theorem ordinary_to_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) {L:ℂ}
    (ord:Tendsto (fun k=>∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n) atTop (𝓝 L)):
    L=2*∑'n:ℕ,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n*(Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ):=by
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
  rw [E,accelerated_twist_radial_value eq sq h t H T]
  congr 1
  apply tsum_congr;intro n
  simp [periodicPrimitive,twistScale,heatCoeff,seriesTerm,jacChar_nat,mul_assoc]
#print axioms ordinary_to_fricke
end PowerfulEuclid.CoefficientGrowth.GaussianShells
