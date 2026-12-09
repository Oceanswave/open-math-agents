import ResidueKernelDecay
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real HurwitzZeta Finset Filter Topology Set

noncomputable def translatedHeat (L u v t:ℝ):ℝ:=
  L*oddKernel ((u/L:ℝ):UnitAddCircle) (L^2*t/π) * evenKernel ((v/L:ℝ):UnitAddCircle) (L^2*t/π)

theorem translated_heat_sum {L t:ℝ} (lp:0<L) (tp:0<t) (u v:ℝ):
    HasSum (fun z:ℤ×ℤ=>(L*(z.1:ℝ)+u)*exp (-t*((L*(z.1:ℝ)+u)^2+(L*(z.2:ℝ)+v)^2))) (translatedHeat L u v t):=by
  let X:=L^2*t/π
  have xp:0<X:=by dsimp [X];positivity
  let a:=fun i:ℤ=>L*((i:ℝ)+u/L)*exp (-π*((i:ℝ)+u/L)^2*X)
  let b:=fun j:ℤ=>exp (-π*((j:ℝ)+v/L)^2*X)
  have A:HasSum a (L*oddKernel ((u/L:ℝ):UnitAddCircle) X):=by
    simpa [a,mul_assoc] using (hasSum_int_oddKernel (u/L) xp).mul_left L
  have B:HasSum b (evenKernel ((v/L:ℝ):UnitAddCircle) X):=hasSum_int_evenKernel _ xp
  have both:=summable_mul_of_summable_norm A.summable.norm B.summable.norm
  have AB:HasSum (fun z:ℤ×ℤ=>a z.1*b z.2) (translatedHeat L u v t):=by
    change HasSum _ ((L*oddKernel _ X)*evenKernel _ X)
    rw [←A.tsum_eq,←B.tsum_eq,tsum_mul_tsum_of_summable_norm A.summable.norm B.summable.norm]
    exact both.hasSum
  apply AB.congr_fun
  intro z
  dsimp only [a,b]
  rw [mul_assoc,←Real.exp_add,show L*((z.1:ℝ)+u/L)=L*(z.1:ℝ)+u by field_simp <;> ring]
  congr 2
  dsimp [X]
  field_simp
  ring

theorem translated_heat_zero {L:ℝ} (lp:0<L) (u v:ℝ) :
    Tendsto (translatedHeat L u v) (𝓝[>] 0) (𝓝 0):=by
  have scale:Tendsto (fun t:ℝ=>L^2*t/π) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have H:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (H.const_mul (L^2)).div_const π
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0<L^2*t/π
      exact div_pos (mul_pos (sq_pos_of_pos lp) ht) pi_pos
  have Z:=((PowerfulEuclid.Theta.shifted_heat_zero ((u/L:ℝ):UnitAddCircle) ((v/L:ℝ):UnitAddCircle)).comp scale).const_mul L
  change Tendsto (fun t=>L*oddKernel _ (L^2*t/π)*evenKernel _ (L^2*t/π)) _ _
  simpa only [Function.comp_def,mul_assoc,mul_zero] using Z

abbrev HeatClasses (b:ℕ):=Fin b × Fin (2*b)
def cosetEquiv (b:ℕ) [NeZero b] : (ℤ×ℤ) ≃ (ℤ×ℤ) × HeatClasses b:=
  ((Int.divModEquiv b).prodCongr (Int.divModEquiv (2*b))).trans (Equiv.prodProdProdComm _ _ _ _)

def classX {b:ℕ} (r:HeatClasses b):ℤ:=4*(r.1.val:ℤ)+1
def classY {b:ℕ} (r:HeatClasses b):ℤ:=2*(r.2.val:ℤ)
def classIndex {b:ℕ} (r:HeatClasses b):ZMod b:=((classX r)^2+(classY r)^2:ℤ)
noncomputable def classHeat {b:ℕ} (r:HeatClasses b) (t:ℝ):ℝ:=
    translatedHeat (4*(b:ℝ)) (classX r) (classY r) t

theorem coset_coordinates (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ) :
    let w:=primaryPoint ((cosetEquiv b).symm (z,r))
    w.re=4*(b:ℤ)*z.1+classX r ∧ w.im=4*(b:ℤ)*z.2+classY r:=by
  change 4*(z.1*(b:ℤ)+(r.1.val:ℤ))+1=4*(b:ℤ)*z.1+(4*(r.1.val:ℤ)+1) ∧
    2*(z.2*((2*b:ℕ):ℤ)+(r.2.val:ℤ))=4*(b:ℤ)*z.2+2*(r.2.val:ℤ)
  push_cast
  constructor <;> ring

theorem coset_index (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ):
    ((heatIndex ((cosetEquiv b).symm (z,r))):ZMod b)=classIndex r:=by
  let v:=(cosetEquiv b).symm (z,r)
  obtain ⟨X,Y⟩:=coset_coordinates b r z
  have N:((heatIndex v:ℕ):ℤ)=((primaryPoint v).re)^2+((primaryPoint v).im)^2:=
    (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
  change (primaryPoint v).re=_ at X
  change (primaryPoint v).im=_ at Y
  have A:=congrArg (fun k:ℤ=>(k:ZMod b)) (N.trans (by rw [X,Y]))
  push_cast at A
  simpa [classIndex] using A

#print axioms translated_heat_sum
#print axioms translated_heat_zero
#print axioms coset_index
end PowerfulEuclid.CoefficientGrowth.GaussianShells
