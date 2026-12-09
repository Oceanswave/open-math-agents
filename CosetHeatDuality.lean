import RadialHeckeDistribution
import BinaryJacobiFourier
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex HurwitzZeta Finset Filter Topology
noncomputable def heatPhase (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ):ℂ:=
    ZMod.stdAddChar ((z.1*classX r+z.2*classY r:ℤ):ZMod (4*b))
noncomputable def residueTransform (b:ℕ) [NeZero b] (w:ZMod b→ℂ) (z:ℤ×ℤ):ℂ:=
    ∑r:HeatClasses b,w (classIndex r)*heatPhase b r z

private theorem phase_exp (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ):
    heatPhase b r z=Complex.exp (2*(Real.pi:ℂ)*I*((classX r:ℂ)/(4*b))*z.1)*
      Complex.exp (2*(Real.pi:ℂ)*I*((classY r:ℂ)/(4*b))*z.2):=by
  unfold heatPhase
  rw [ZMod.stdAddChar_coe,←Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def dualClassHeat (b:ℕ) (r:HeatClasses b) (x:ℝ):ℝ:=
    sinKernel (((classX r:ℝ)/(4*b):ℝ):UnitAddCircle) x *
      cosKernel (((classY r:ℝ)/(4*b):ℝ):UnitAddCircle) x

theorem dual_class_sum (b:ℕ) [NeZero b] (r:HeatClasses b) {x:ℝ} (xp:0<x):
    HasSum (fun z:ℤ×ℤ=> -I*(z.1:ℂ)*heatPhase b r z*
        (Real.exp (-Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*x):ℝ)) (dualClassHeat b r x:ℂ):=by
  let L:ℝ:=4*b
  let a:ℝ:=(classX r:ℝ)/L
  let d:ℝ:=(classY r:ℝ)/L
  let f:=fun n:ℤ=> -I*(n:ℂ)*Complex.exp (2*(Real.pi:ℂ)*I*a*n)*(Real.exp (-Real.pi*(n:ℝ)^2*x):ℝ)
  let g:=fun n:ℤ=>Complex.exp (2*(Real.pi:ℂ)*I*d*n)*(Real.exp (-Real.pi*(n:ℝ)^2*x):ℝ)
  have A:HasSum f (sinKernel (a:UnitAddCircle) x:ℂ):=hasSum_int_sinKernel a xp
  have B:HasSum g (cosKernel (d:UnitAddCircle) x:ℂ):=hasSum_int_cosKernel d xp
  have both:=summable_mul_of_summable_norm A.summable.norm B.summable.norm
  have AB:HasSum (fun z:ℤ×ℤ=>f z.1*g z.2) (dualClassHeat b r x:ℂ):=by
    change HasSum _ (↑(sinKernel (a:UnitAddCircle) x*cosKernel (d:UnitAddCircle) x):ℂ)
    rw [Complex.ofReal_mul,←A.tsum_eq,←B.tsum_eq,tsum_mul_tsum_of_summable_norm A.summable.norm B.summable.norm]
    exact both.hasSum
  apply AB.congr_fun
  intro z
  rw [phase_exp,show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*x= -Real.pi*(z.1:ℝ)^2*x+ -Real.pi*(z.2:ℝ)^2*x by ring,Real.exp_add,Complex.ofReal_mul]
  dsimp only [f,g,a,d,L]
  push_cast
  ring

theorem class_dual_scale (b:ℕ) [NeZero b] (r:HeatClasses b) {t:ℝ} (tp:0<t):
    let L:ℝ:=4*b;let x:=L^2*t/Real.pi
    classHeat r t=L/x^2*dualClassHeat b r (1/x):=by
  let L:ℝ:=4*b
  let x:=L^2*t/Real.pi
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have X:0<x:=by dsimp [x,L];positivity
  change L*oddKernel _ x*evenKernel _ x=L/x^2*(_*_)
  rw [oddKernel_functional_equation,evenKernel_functional_equation]
  have S:x^(3/2:ℝ)*x^(1/2:ℝ)=x^2:=by rw [←Real.rpow_add X];norm_num
  rw [←S]
  ring

theorem periodic_heat_dual_sum (b:ℕ) [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    let L:ℝ:=4*b;let x:=L^2*t/Real.pi
    HasSum (fun z:ℤ×ℤ=>(L/x^2:ℝ)*(-I*(z.1:ℂ))*residueTransform b w z*
      (Real.exp (-Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)):ℝ)) (periodicHeat w t):=by
  let L:ℝ:=4*b
  let x:=L^2*t/Real.pi
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have X:0<x:=by dsimp [x,L];positivity
  let g:=fun (z:ℤ×ℤ)=>(Real.exp (-Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)):ℝ)
  have D (r:HeatClasses b):HasSum
      (fun z:ℤ×ℤ=>(w (classIndex r)*(L/x^2:ℝ))*(-I*(z.1:ℂ)*heatPhase b r z*(g z:ℂ))) (w (classIndex r)*(classHeat r t:ℂ)):=by
    have A:=(dual_class_sum b r (one_div_pos.mpr X)).mul_left (w (classIndex r)*(L/x^2:ℝ))
    have E:classHeat r t=L/x^2*dualClassHeat b r (1/x):=class_dual_scale b r tp
    rw [E,Complex.ofReal_mul,←mul_assoc];exact A
  apply (hasSum_sum (s:=Finset.univ) (fun r _=>D r)).congr_fun
  intro z
  simp only [residueTransform,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  dsimp only [g,L,x]
  ring
#print axioms dual_class_sum
#print axioms class_dual_scale
#print axioms periodic_heat_dual_sum
end PowerfulEuclid.CoefficientGrowth.GaussianShells
