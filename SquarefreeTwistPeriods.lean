import SquarefreeNormEigenvalue
import GeometricTwistTail
open private PowerfulEuclid.CoefficientGrowth.GaussianShells.X PowerfulEuclid.CoefficientGrowth.GaussianShells.Y PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair PowerfulEuclid.CoefficientGrowth.GaussianShells.pair_sum from TwistResiduePhases
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex ZMod Finset PowerfulEuclid.TwistSymbols Filter Topology
theorem squarefree_twist_residue_transform {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (z:ℤ×ℤ):
    residueTransform b (jacChar b) z=
      if Even z.2 then phase 4 z.1*(2*(b:ℂ))*jacChar b ((z.1^2+z.2^2:ℤ):ZMod b) else 0:=by
  let t:ZMod b:=(2*k+1:ℕ)
  have T:2*t=1:=by
    have Z:((4*k+1:ℕ):ZMod b)=0:=by rw [←eq,ZMod.natCast_self]
    dsimp only [t];push_cast at Z ⊢;linear_combination Z
  let i:ZMod b:= -(k:ZMod b)*(z.1:ZMod b)
  let j:ZMod b:= -(k:ZMod b)*(z.2:ZMod b)
  have odd:b%2=1:=by omega
  have P (u:ℕ): (∑v∈range (2*b),phase 4 (2*(z.2*v))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=
      if Even z.2 then 2*∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v) else 0:=
     double_period_sum odd z.2 (fun y=>PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (2*y))
  unfold residueTransform
  simp_rw [entry_phase eq]
  simp only [Fintype.sum_prod_type,HeatClasses]
  change (∑u:Fin b,∑v:Fin (2*b),phase 4 z.1*phase 4 (2*(z.2*(v.val:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=_
  simp_rw [mul_assoc,←mul_sum]
  have E (u:Fin b):(∑v:Fin (2*b),phase 4 (2*(z.2*(v.val:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=
     if Even z.2 then 2*∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v) else 0:=by
    exact (Fin.sum_univ_eq_sum_range (fun v:ℕ=>phase 4 (2*(z.2*(v:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v)) (2*b)).trans (P u)
  simp_rw [E]
  by_cases even:Even z.2
  · simp only [even,if_true,←mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun u:ℕ=>∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v)) b,PowerfulEuclid.CoefficientGrowth.GaussianShells.pair_sum t T]
    change phase 4 z.1*(2*(∑v:ZMod b×ZMod b,jacChar b (v.1^2+v.2^2)*stdAddChar (i*v.1+j*v.2)))=_
    rw [odd_norm_fourier odd sq]
    have K4:4*(k:ZMod b)= -1:=by
      have A:((b:ℕ):ZMod b)=4*(k:ZMod b)+1:=by simpa using congrArg (fun v:ℕ=>(v:ZMod b)) eq
      rw [ZMod.natCast_self] at A
      linear_combination -A
    have unit:jacChar b (k:ZMod b)≠0:=by
      have A:=congrArg (jacChar b) K4
      rw [map_mul, jacChar_reflect (by omega),map_one] at A
      intro bad;rw [bad,mul_zero] at A;exact zero_ne_one A
    have unit2:jacChar b (k:ZMod b)^2=1:=by
      rw [jacChar_nat] at unit ⊢
      rcases jacobiSym.trichotomy (k:ℤ) b with g|g|g
      · exact (unit (by rw [g];norm_num)).elim
      · rw [g];norm_num
      · rw [g];norm_num
    have normId:i^2+j^2=(k:ZMod b)^2*((z.1^2+z.2^2:ℤ):ZMod b):=by dsimp [i,j];push_cast;ring
    rw [normId,map_mul,map_pow,unit2,one_mul]
  · simp [even]
theorem squarefree_twist_heat_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {s:ℝ} (sp:0<s):
    periodicHeat (jacChar b) s=((twistScale b/s)^2:ℝ)*periodicHeat (jacChar b) ((twistScale b)^2/s):=by
  let L:ℝ:=4*b
  let x:=L^2*s/Real.pi
  let u:=Real.pi/x
  let A:ℂ:=(L/x^2:ℝ)*(2*(b:ℂ))
  let P:=periodicHeat (jacChar b)
  have bp:0 < (b:ℝ):=by exact_mod_cast NeZero.pos b
  have lp:0<L:=by dsimp [L];positivity
  have xp:0<x:=by dsimp [x];positivity
  have up:0<u:=div_pos Real.pi_pos xp
  have orig:=periodic_heat_dual_sum b (jacChar b) sp
  have D:HasSum (fun z=>A*fourTerm b u z) (P s):=by
    apply orig.congr_fun
    intro z
    rw [squarefree_twist_residue_transform eq sq]
    change A*fourTerm b u z=(L/x^2:ℝ)*(-I*(z.1:ℂ))*(if Even z.2 then _ else 0)*(Real.exp _:ℝ)
    by_cases E:Even z.2
    · simp only [fourTerm,E,if_true,twistRaw]
      rw [show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)= -u*((z.1:ℝ)^2+(z.2:ℝ)^2) by dsimp [u];ring]
      dsimp only [A]
      ring
    · simp [E,fourTerm]
  have Q:HasSum (primaryTerm b u) (P u):=primary_full_sum b up
  have DD:=D.add (flipX.hasSum_iff.mpr D)
  have QQ:=(Q.add (flipX.hasSum_iff.mpr Q)).mul_left (A*2)
  have num:P s+P s=(A*2)*(P u+P u):=by
    apply DD.unique
    apply QQ.congr_fun
    intro z
    change A*fourTerm b u z+A*fourTerm b u (flipX z)=A*2*(primaryTerm b u z+primaryTerm b u (flipX z))
    rw [←mul_add,folded_terms];ring
  have E:u=(twistScale b)^2/s:=by
    dsimp [u,x,L,twistScale];field_simp [sp.ne',bp.ne',Real.pi_ne_zero]
    <;> ring
  have scale:A*2=(((twistScale b/s)^2:ℝ):ℂ):=by
    dsimp [A,x,L,twistScale]
    push_cast
    have B:(b:ℂ)≠0:=by exact_mod_cast bp.ne'
    have Pi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    have S:(s:ℂ)≠0:=by exact_mod_cast sp.ne'
    field_simp [B,Pi,S]
    <;> ring
  rw [scale,E] at num
  change P s=_ at *
  linear_combination num/2
theorem squarefree_twist_primitive_reflection {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {s:ℝ} (sp:0<s):
    periodicPrimitive (jacChar b) s+periodicPrimitive (jacChar b) ((twistScale b)^2/s)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  let F:=fun s:ℝ=>P s+P (c^2/s)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have flat (s:ℝ) (sp:0<s):HasDerivAt F 0 s:=by
    have inv:HasDerivAt (fun x:ℝ=>c^2/x) (-(c/s)^2) s:=by
      simpa [Pi.div_def,div_pow,neg_div] using ((hasDerivAt_const s (c^2)).div (hasDerivAt_id s) sp.ne')
    have d:=(periodic_primitive_derivative (jacChar b) sp).add
      ((periodic_primitive_derivative (jacChar b) (div_pos (sq_pos_of_pos cp) sp)).scomp s inv)
    have v: -periodicHeat (jacChar b) s+(-(c/s)^2) • (-(periodicHeat (jacChar b) (c^2/s)))=0:=by
      rw [squarefree_twist_heat_fricke eq sq sp,Complex.real_smul,Complex.ofReal_neg]
      dsimp only [c];ring
    rw [←v];exact d
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) sp cp
  change F s=2*P c
  rw [con]
  dsimp only [F]
  rw [show c^2/c=c by field_simp [cp.ne'],two_mul]

theorem squarefree_accelerated_twist_radial_value {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
   :
    radialValue (jacChar b)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have inf:Tendsto (fun s:ℝ=>c^2/s) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos cp))
  have R: Tendsto (fun _:ℝ=>2*P c) (𝓝[>] 0) (𝓝 (2*P c)):=tendsto_const_nhds
  have Z:=R.sub ((periodic_zero_at_infinity (jacChar b)).comp inf)
  rw [sub_zero] at Z
  apply tendsto_nhds_unique (primitive_at_cusp (jacChar b))
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with s sp
  change 2*P c-P (c^2/s)=P s
  exact sub_eq_iff_eq_add.mpr (squarefree_twist_primitive_reflection eq sq sp).symm
#print axioms squarefree_twist_residue_transform
#print axioms squarefree_twist_heat_fricke
#print axioms squarefree_twist_primitive_reflection
#print axioms squarefree_accelerated_twist_radial_value
end PowerfulEuclid.CoefficientGrowth.GaussianShells
