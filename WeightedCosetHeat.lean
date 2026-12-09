import CosetHeatExpansion
open private PowerfulEuclid.CoefficientGrowth.GaussianShells.fiberShell from GaussianHeatTrace
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Finset Filter Topology

noncomputable def weightedPoint {b:ℕ} (w:ZMod b→ℂ) (t:ℝ) (v:ℤ×ℤ):ℂ:=
  w (heatIndex v:ZMod b)*(((primaryPoint v).re:ℝ)*exp (-t*(heatIndex v:ℝ)):ℝ)

noncomputable def periodicHeat {b:ℕ} (w:ZMod b→ℂ) (t:ℝ):ℂ:=
  ∑r:HeatClasses b,w (classIndex r)*(classHeat r t:ℂ)

theorem weighted_summable {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    Summable (weightedPoint w t):=by
  let C:=∑j:ZMod b,‖w j‖
  have bnd (j:ZMod b):‖w j‖≤C:=single_le_sum (fun k _=>norm_nonneg (w k)) (mem_univ j)
  apply ((lattice_heat tp).summable.norm.mul_left C).of_norm_bounded
  intro v
  unfold weightedPoint
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (bnd _) (norm_nonneg _)

theorem point_coset_sum {b:ℕ} [NeZero b] (w:ZMod b→ℂ) (r:HeatClasses b) {t:ℝ} (tp:0<t):
    HasSum (fun z:ℤ×ℤ=>weightedPoint w t ((cosetEquiv b).symm (z,r))) (w (classIndex r)*(classHeat r t:ℂ)):=by
  have lp:0<(4:ℝ)*b:=by exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos b)
  have T:=translated_heat_sum lp tp (classX r) (classY r)
  have U:= (Complex.ofRealCLM.hasSum T).mul_left (w (classIndex r))
  apply U.congr_fun
  intro z
  let v:=(cosetEquiv b).symm (z,r)
  obtain ⟨X,Y⟩:=coset_coordinates b r z
  change (primaryPoint v).re=_ at X
  change (primaryPoint v).im=_ at Y
  have A:((primaryPoint v).re:ℝ)=4*(b:ℝ)*(z.1:ℝ)+(classX r:ℝ):=by exact_mod_cast X
  have N:((heatIndex v:ℕ):ℤ)=((primaryPoint v).re)^2+((primaryPoint v).im)^2:=
    (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
  rw [X,Y] at N
  have E:(heatIndex v:ℝ)=(4*(b:ℝ)*(z.1:ℝ)+(classX r:ℝ))^2+(4*(b:ℝ)*(z.2:ℝ)+(classY r:ℝ))^2:=by exact_mod_cast N
  change w (heatIndex v:ZMod b)*(((primaryPoint v).re:ℝ)*exp (-t*(heatIndex v:ℝ)):ℝ)=_
  rw [show (heatIndex v:ZMod b)=classIndex r from coset_index b r z,E,A]
  rfl

theorem periodic_point_heat {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    HasSum (weightedPoint w t) (periodicHeat w t):=by
  let e:=((Equiv.prodComm (HeatClasses b) (ℤ×ℤ)).trans (cosetEquiv b).symm)
  let g:HeatClasses b × (ℤ×ℤ)→ℂ:=(weightedPoint w t) ∘ e
  have sum:Summable g:=e.summable_iff.mpr (weighted_summable w tp)
  have h (r:HeatClasses b):HasSum (fun z=>g (r,z)) (w (classIndex r)*(classHeat r t:ℂ)):=point_coset_sum w r tp
  apply e.hasSum_iff.mp
  have val:=sum.tsum_prod' (fun r=>(h r).summable)
  simp only [(h _).tsum_eq,tsum_fintype] at val
  change HasSum g (∑r:HeatClasses b,w (classIndex r)*(classHeat r t:ℂ))
  rw [←val];exact sum.hasSum

theorem periodic_curve_heat {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    HasSum (fun n:ℕ=>w (n:ZMod b)*(((baseCurve ℚ).LFunction n:ℝ)*exp (-t*n):ℝ)) (periodicHeat w t):=by
  apply ((periodic_point_heat w tp).tsum_fiberwise heatIndex).congr_fun
  intro n
  let g:=fun v:{v:ℤ×ℤ // heatIndex v=n}=>((primaryPoint v.val).re:ℝ)*exp (-t*n)
  have raw:(∑'v:{v:ℤ×ℤ // heatIndex v=n},g v)=((baseCurve ℚ).LFunction n:ℝ)*exp (-t*n):=by
    let k:=fun z:{z:GaussianInt // z∈shell n}=>(z.val.re:ℝ)*exp (-t*n)
    change (∑'v:{v:ℤ×ℤ // heatIndex v=n},k (PowerfulEuclid.CoefficientGrowth.GaussianShells.fiberShell n v))=_
    rw [(PowerfulEuclid.CoefficientGrowth.GaussianShells.fiberShell n).tsum_eq k,tsum_fintype,real_coefficient,Int.cast_sum]
    simp [k,←sum_mul]
    exact Finset.sum_attach (shell n) (fun z=>z.toComplex.re)
  change _ = ∑'v:{v:ℤ×ℤ // heatIndex v=n},weightedPoint w t v.val
  simp only [weightedPoint]
  rw [←raw,Complex.ofReal_tsum,←tsum_mul_left]
  apply tsum_congr;intro v
  dsimp only [g];rw [v.property]

theorem periodic_heat_zero {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (periodicHeat w) (𝓝[>] 0) (𝓝 0):=by
  have lp:0<(4:ℝ)*b:=by exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos b)
  have T (r:HeatClasses b):Tendsto (fun t=>w (classIndex r)*(classHeat r t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero,mul_zero,Function.comp_def,classHeat] using
      ((Complex.continuous_ofReal.tendsto _).comp (translated_heat_zero lp (classX r) (classY r))).const_mul (w (classIndex r))
  change Tendsto (fun t=>∑r:HeatClasses b,w (classIndex r)*(classHeat r t:ℂ)) _ _
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (s:=Finset.univ) (fun r _=>T r)
#print axioms periodic_curve_heat
#print axioms periodic_heat_zero
end PowerfulEuclid.CoefficientGrowth.GaussianShells
