import GaussianHeatTrace
namespace PowerfulEuclid.Theta
open Real HurwitzZeta Filter Topology Finset

theorem quarter_sine_identity {t:ℝ} (tp:0<t) :
    sinKernel ((1/4:ℝ):UnitAddCircle) t=8*oddKernel ((1/4:ℝ):UnitAddCircle) (16*t) := by
  let a:=fun n:ℕ=>2*(n:ℝ)*Real.sin (2*π*(1/4)*(n:ℝ))*exp (-π*(n:ℝ)^2*t)
  let b:=fun n:ℕ=>((n:ℝ)+1/4)*exp (-π*((n:ℝ)+1/4)^2*(16*t))+
      (-((n:ℝ)+1)+1/4)*exp (-π*(-((n:ℝ)+1)+1/4)^2*(16*t))
  have A:HasSum a (sinKernel ((1/4:ℝ):UnitAddCircle) t):=hasSum_nat_sinKernel _ tp
  have B:HasSum b (oddKernel ((1/4:ℝ):UnitAddCircle) (16*t)):=by
    simpa [b] using (hasSum_int_oddKernel (1/4) (show 0<16*t by positivity)).nat_add_neg_add_one
  have phase (k j:ℕ):Real.sin (2*π*(1/4)*((4*k+j:ℕ):ℝ))=Real.sin ((j:ℝ)*(π/2)):=by
    push_cast
    rw [show 2*π*(1/4)*(4*(k:ℝ)+j)=(j:ℝ)*(π/2)+(k:ℝ)*(2*π) by ring,Real.sin_add_nat_mul_two_pi]
  have blocks (n:ℕ):(∑j∈range (4*n),a j)=8*∑k∈range n,b k:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Nat.mul_succ,sum_range_add,ih,Finset.sum_range_succ b n,mul_add]
      congr 1
      have three:Real.sin ((3:ℝ)*(π/2))= -1:=by rw [show 3*(π/2)=π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]
      simp only [sum_range_succ,sum_range_zero,zero_add,a,phase]
      norm_num [three,show (2:ℝ)*(π/2)=π by ring,b]
      ring_nf
  have inf:Tendsto (fun k:ℕ=>4*k) atTop atTop:=tendsto_atTop_mono (f:=id) (fun k=>by dsimp;omega) tendsto_id
  exact tendsto_nhds_unique ((A.tendsto_sum_nat.comp inf).congr blocks) (B.tendsto_sum_nat.const_mul 8)

end PowerfulEuclid.Theta

namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real HurwitzZeta

noncomputable def centralScale:ℝ:=π/4
theorem centralScale_pos:0<centralScale:=by unfold centralScale;positivity

theorem curve_heat_fricke {t:ℝ} (tp:0<t) :
    heatValue t=(centralScale/t)^2*heatValue (centralScale^2/t) := by
  let x:=4*t/π
  have xp:0<x:=by dsimp [x];positivity
  have ox:16*t/π=4*x:=by dsimp [x];ring
  have dualO:16*(centralScale^2/t)/π=16/(4*x):=by dsimp [centralScale,x];field_simp
  have dualE:4*(centralScale^2/t)/π=1/x:=by dsimp [centralScale,x];field_simp
  have scale:centralScale/t=1/x:=by dsimp [centralScale,x];field_simp
  rw [heatValue,ox,oddKernel_functional_equation,evenKernel_functional_equation,
    PowerfulEuclid.Theta.quarter_sine_identity (by positivity : 0<1/(4*x)),←evenKernel_eq_cosKernel_of_zero,
    heatValue,dualO,dualE,scale,show 16*(1/(4*x))=16/(4*x) by ring]
  let A:=oddKernel ((1/4:ℝ):UnitAddCircle) (16/(4*x))
  let B:=evenKernel 0 (1/x)
  change 4*(1/(4*x)^(3/2:ℝ)*(8*A))*(1/x^(1/2:ℝ)*B)=(1/x)^2*(4*A*B)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) xp.le]
  have four:(4:ℝ)^(3/2:ℝ)=8:=by norm_num [Real.rpow_div_two_eq_sqrt]
  rw [four]
  have powers:x^(3/2:ℝ)*x^(1/2:ℝ)=x^2:=by
    rw [←Real.rpow_add xp];norm_num
  have h1:0<x^(3/2:ℝ):=Real.rpow_pos_of_pos xp _
  have h2:0<x^(1/2:ℝ):=Real.rpow_pos_of_pos xp _
  calc
    _ = 4*A*B/(x^(3/2:ℝ)*x^(1/2:ℝ)) := by ring
    _ = _ := by rw [powers];ring

#print axioms curve_heat_fricke
end PowerfulEuclid.CoefficientGrowth.GaussianShells
