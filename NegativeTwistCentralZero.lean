import NegativeTwistTransform
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex ZMod Finset PowerfulEuclid.TwistSymbols Filter Topology
theorem negative_twist_heat_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+3) (sq:Squarefree b)
    {s:ℝ} (sp:0<s):
    periodicHeat (jacChar b) s= -((twistScale b/s)^2:ℝ)*periodicHeat (jacChar b) ((twistScale b)^2/s):=by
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
  have D0:HasSum (fun z=>(-A)*fourTerm b u (flipX z)) (P s):=by
    apply orig.congr_fun
    intro z
    rw [negative_twist_residue_transform eq sq]
    change (-A)*fourTerm b u (flipX z)=(L/x^2:ℝ)*(-I*(z.1:ℂ))*(if Even z.2 then _ else 0)*(Real.exp _:ℝ)
    by_cases E:Even z.2
    · simp only [fourTerm,flipX,Equiv.coe_fn_mk,E,if_true,twistRaw,neg_sq,Int.cast_neg]
      rw [show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)= -u*((z.1:ℝ)^2+(z.2:ℝ)^2) by dsimp [u];ring]
      dsimp only [A]
      ring
    · simp [E,fourTerm,flipX]
  have D:HasSum (fun z=>(-A)*fourTerm b u z) (P s):=flipX.hasSum_iff.mp D0
  have Q:HasSum (primaryTerm b u) (P u):=primary_full_sum b up
  have DD:=D.add (flipX.hasSum_iff.mpr D)
  have QQ:=(Q.add (flipX.hasSum_iff.mpr Q)).mul_left (-(A*2))
  have num:P s+P s=(-(A*2))*(P u+P u):=by
    apply DD.unique
    apply QQ.congr_fun
    intro z
    change (-A)*fourTerm b u z+(-A)*fourTerm b u (flipX z)=(-(A*2))*(primaryTerm b u z+primaryTerm b u (flipX z))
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
theorem negative_twist_primitive_reflection {b k:ℕ} [NeZero b] (eq:b=4*k+3) (sq:Squarefree b)
    {s:ℝ} (sp:0<s):
    periodicPrimitive (jacChar b) s=periodicPrimitive (jacChar b) ((twistScale b)^2/s):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  let F:=fun s:ℝ=>P s-P (c^2/s)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have flat (s:ℝ) (sp:0<s):HasDerivAt F 0 s:=by
    have inv:HasDerivAt (fun x:ℝ=>c^2/x) (-(c/s)^2) s:=by
      simpa [Pi.div_def,div_pow,neg_div] using ((hasDerivAt_const s (c^2)).div (hasDerivAt_id s) sp.ne')
    have d:=(periodic_primitive_derivative (jacChar b) sp).sub
      ((periodic_primitive_derivative (jacChar b) (div_pos (sq_pos_of_pos cp) sp)).scomp s inv)
    have v: -periodicHeat (jacChar b) s-(-(c/s)^2) • (-(periodicHeat (jacChar b) (c^2/s)))=0:=by
      rw [negative_twist_heat_fricke eq sq sp,Complex.real_smul,Complex.ofReal_neg]
      dsimp only [c];ring
    rw [←v];exact d
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) sp cp
  have Z:F c=0:=by dsimp only [F];rw [show c^2/c=c by field_simp [cp.ne'],sub_self]
  exact sub_eq_zero.mp (con.trans Z)
theorem negative_twist_central_zero {b k:ℕ} [NeZero b] (eq:b=4*k+3) (sq:Squarefree b)
   :
    radialValue (jacChar b)=0:=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have inf:Tendsto (fun s:ℝ=>c^2/s) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos cp))
  apply tendsto_nhds_unique (primitive_at_cusp (jacChar b))
  apply ((periodic_zero_at_infinity (jacChar b)).comp inf).congr'
  filter_upwards [self_mem_nhdsWithin] with s sp
  exact (negative_twist_primitive_reflection eq sq sp).symm
#print axioms negative_twist_heat_fricke
#print axioms negative_twist_primitive_reflection
#print axioms negative_twist_central_zero
end PowerfulEuclid.CoefficientGrowth.GaussianShells
