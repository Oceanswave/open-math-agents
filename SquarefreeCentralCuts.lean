import SquarefreeTwistPeriods
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset PowerfulEuclid.TwistSymbols PowerfulEuclid.RadialLimits

theorem squarefree_ordinary_to_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {L:ℂ}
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
  rw [E,squarefree_accelerated_twist_radial_value eq sq]
  congr 1
  apply tsum_congr;intro n
  simp [periodicPrimitive,twistScale,heatCoeff,seriesTerm,jacChar_nat,mul_assoc]
open Real
theorem squarefree_cut_bound {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (N:ℕ):
    let r:=Real.exp (-(Real.pi/(4*b)))
    ‖radialValue (jacChar b)-2*∑n∈range N,centralTerm b n‖≤2*r^N/(1-r):=by
  let r:=Real.exp (-(Real.pi/(4*b)))
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have lo:0≤r:=(exp_pos _).le
  have hi:r<1:=by dsimp [r];rw [Real.exp_lt_one_iff,neg_lt_zero];positivity
  have bound (n:ℕ):‖centralTerm b n‖≤r^n:=by
    have E:Real.exp (-(Real.pi/(4*b))*(n:ℝ))=r^n:=by rw [mul_comm,Real.exp_nat_mul]
    rw [centralTerm,norm_mul,Complex.norm_real,E,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lo n)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (twisted_coeff_bound b n) (pow_nonneg lo n)
  have id:radialValue (jacChar b)=2*∑'n,centralTerm b n:=by
    rw [squarefree_accelerated_twist_radial_value eq sq]
    congr 1
    apply tsum_congr;intro n
    simp [centralTerm,twistScale,heatCoeff,seriesTerm,jacChar_nat,mul_assoc]
  rw [id,←mul_sub,norm_mul]
  have D:=geometric_cut_bound lo hi bound N
  norm_num only [Complex.norm_ofNat]
  change 2*‖_‖≤2*r^N/(1-r)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left D (by norm_num)
#print axioms squarefree_cut_bound
#print axioms squarefree_ordinary_to_fricke
end PowerfulEuclid.CoefficientGrowth.GaussianShells
